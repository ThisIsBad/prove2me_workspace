import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_residual
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive
import Definitions.Def_ShadowBootstrap_twoLayer
import Definitions.Def_ShadowBootstrap_shadowSecondMoment

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section vec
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

lemma fr_nonneg (A : Matrix α α ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma tr_cs (A B : Matrix α α ℂ) : ‖(A * B).trace‖ ^ 2 ≤ frobSq A * frobSq B := by
  have h := bk_cs (fun p : α × α => star (A p.1 p.2)) (fun p : α × α => B p.2 p.1)
  have h1 : braket (fun p : α × α => star (A p.1 p.2)) (fun p : α × α => B p.2 p.1)
      = (A * B).trace := by
    simp [braket, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : vnormSq (fun p : α × α => star (A p.1 p.2)) = frobSq A := by
    simp [vnormSq, frobSq, Fintype.sum_prod_type]
  have h3 : vnormSq (fun p : α × α => B p.2 p.1) = frobSq B := by
    simp only [vnormSq, frobSq, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rwa [h1, h2, h3] at h

lemma fr_split (O : Matrix α α ℂ) :
    frobSq ((1 / 2 : ℂ) • (O + star O)) + frobSq ((-Complex.I / 2) • (O - star O)) = frobSq O := by
  have key : ∀ x y : ℂ, ‖(1 / 2 : ℂ) * (x + star y)‖ ^ 2 + ‖(-Complex.I / 2) * (x - star y)‖ ^ 2
      = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    intro x y
    simp only [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h : frobSq ((1 / 2 : ℂ) • (O + star O)) + frobSq ((-Complex.I / 2) • (O - star O))
      = ∑ a, ∑ b, (‖O a b‖ ^ 2 + ‖O b a‖ ^ 2) / 2 := by
    simp only [frobSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← key]
    simp [Matrix.star_apply]
  rw [h]
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖O b a‖ ^ 2)]
  simp only [frobSq]; ring

lemma psd_entry [DecidableEq α] {ρ : Matrix α α ℂ} (h : ρ.PosSemidef) (a b : α) :
    ‖ρ a b‖ ^ 2 ≤ (ρ a a).re * (ρ b b).re := by
  have hd := (h.submatrix ![a, b]).det_nonneg
  have hba : ρ b a = star (ρ a b) := (h.isHermitian.apply b a).symm
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hba,
    Complex.star_def, Complex.mul_conj'] at hd
  have ha := h.diag_nonneg (i := a)
  rw [Complex.le_def] at ha hd
  have ha2 : (ρ a a).im = 0 := by simpa using ha.2.symm
  have h1 := hd.1
  have e : ((‖ρ a b‖ : ℂ) ^ 2).re = ‖ρ a b‖ ^ 2 := by norm_cast
  rw [Complex.sub_re, Complex.mul_re, ha2, e] at h1
  simp at h1
  linarith

lemma fr_state_le [DecidableEq α] {ρ : Matrix α α ℂ} (h : ρ.PosSemidef) :
    frobSq ρ ≤ (ρ.trace).re ^ 2 := by
  have : (ρ.trace).re = ∑ a, (ρ a a).re := by simp [Matrix.trace]
  rw [this, pow_two, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => psd_entry h a b

lemma kb_psd [DecidableEq α] (v : α → ℂ) : (ketbra v v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma kb_trace (u v : α → ℂ) : (ketbra u v).trace = braket v u := by
  simp [ketbra, Matrix.trace, Matrix.vecMulVec_apply, braket, mul_comm]

lemma tr_mul_kb (A : Matrix α α ℂ) (u v : α → ℂ) :
    (A * ketbra u v).trace = braket v (A.mulVec u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, Matrix.vecMulVec_apply, braket,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp; ring

lemma fr_kb (u v : α → ℂ) : frobSq (ketbra u v) = vnormSq u * vnormSq v := by
  simp [frobSq, ketbra, Matrix.vecMulVec_apply, vnormSq, mul_pow, Finset.sum_mul_sum]

lemma vn_smul (c : ℂ) (v : α → ℂ) : vnormSq (c • v) = ‖c‖ ^ 2 * vnormSq v := by
  simp [vnormSq, mul_pow, Finset.mul_sum]
end vec

section iid
variable {Ω : Type} [Fintype Ω]

lemma sum_cons {M : Type} [AddCommMonoid M] (N : ℕ) (F : (Fin (N + 1) → Ω) → M) :
    ∑ ω, F ω = ∑ x : Ω, ∑ ω' : Fin N → Ω, F (Fin.cons x ω') := by
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma iid_one (p : Ω → ℝ) (hp : ∑ x, p x = 1) (N : ℕ) :
    ∑ ω : Fin N → Ω, ∏ i, p (ω i) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one, hp]

lemma iid_mean' (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (N : ℕ) (c : ℂ) :
    ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * (∑ i, f (ω i) + c) =
      N * (∑ x, (p x : ℂ) * f x) + c := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ x : Ω, ∑ ω' : Fin N → Ω, ((p x * ∏ i, p (ω' i) : ℝ) : ℂ) *
        (f x + ∑ i, f (ω' i) + c) = p x * (N * (∑ x, (p x : ℂ) * f x) + (f x + c)) := by
      intro x
      rw [← ih (f x + c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl fun x _ => this x]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hp' : ∑ x, (p x : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp]; simp
    rw [hp']; push_cast; ring

lemma iid_var' (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (hf : ∑ x, (p x : ℂ) * f x = 0)
    (N : ℕ) (c : ℂ) :
    ∑ ω : Fin N → Ω, (∏ i, p (ω i)) * ‖∑ i, f (ω i) + c‖ ^ 2 =
      N * (∑ x, p x * ‖f x‖ ^ 2) + ‖c‖ ^ 2 := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ x : Ω, ∑ ω' : Fin N → Ω, (p x * ∏ i, p (ω' i)) *
        ‖f x + ∑ i, f (ω' i) + c‖ ^ 2 = p x * (N * (∑ x, p x * ‖f x‖ ^ 2) + ‖f x + c‖ ^ 2) := by
      intro x
      rw [← ih (f x + c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [mul_assoc]; congr 3; ring_nf
    simp only [this]
    have h2 : ∀ x, ‖f x + c‖ ^ 2 = ‖f x‖ ^ 2 + ‖c‖ ^ 2 + 2 * (f x * star c).re := by
      intro x
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have h3 : ∑ x, p x * (2 * (f x * star c).re) = 0 := by
      have : (∑ x, (p x : ℂ) * f x) * star c = 0 := by rw [hf, zero_mul]
      have h4 := congrArg Complex.re this
      rw [Finset.sum_mul, Complex.re_sum] at h4
      calc _ = 2 * ∑ x, ((p x : ℂ) * f x * star c).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_assoc, Complex.re_ofReal_mul]; ring
        _ = 0 := by rw [h4]; simp
    simp only [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, h3]
    push_cast; ring

lemma iid_mean (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i)) =
      ∑ x, (p x : ℂ) * f x := by
  have h := iid_mean' p hp f N 0
  simp only [add_zero] at h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc _ = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * ∑ i, f (ω i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
    _ = _ := by rw [h]; push_cast; field_simp

lemma var_eq (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (m : ℂ)
    (hm : ∑ x, (p x : ℂ) * f x = m) :
    ∑ x, p x * ‖f x - m‖ ^ 2 = ∑ x, p x * ‖f x‖ ^ 2 - ‖m‖ ^ 2 := by
  have h2 : ∀ x, ‖f x - m‖ ^ 2 = ‖f x‖ ^ 2 + ‖m‖ ^ 2 - 2 * (f x * star m).re := by
    intro x
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have h3 : ∑ x, p x * (2 * (f x * star m).re) = 2 * ‖m‖ ^ 2 := by
    have : (∑ x, (p x : ℂ) * f x) * star m = m * star m := by rw [hm]
    have h4 := congrArg Complex.re this
    rw [Finset.sum_mul, Complex.re_sum] at h4
    calc _ = 2 * ∑ x, ((p x : ℂ) * f x * star m).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_assoc, Complex.re_ofReal_mul]; ring
      _ = _ := by
          rw [h4, Complex.star_def, Complex.mul_conj']
          norm_cast
  simp only [h2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, h3]
  ring

lemma iid_var (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (m c : ℂ)
    (hm : ∑ x, (p x : ℂ) * f x = m) (N : ℕ) (hN : 1 ≤ N) :
    ∑ ω : Fin N → Ω, (∏ i, p (ω i)) * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 =
      ‖m - c‖ ^ 2 + 1 / N * (∑ x, p x * ‖f x‖ ^ 2 - ‖m‖ ^ 2) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hp' : ∑ x, (p x : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp]; simp
  have h0 : ∑ x, (p x : ℂ) * (f x - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp', hm]; ring
  have h := iid_var' p hp (fun x => f x - m) h0 N (N * (m - c))
  have h1 : ∀ ω : Fin N → Ω, ‖∑ i, (f (ω i) - m) + N * (m - c)‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 := by
    intro ω
    have : ∑ i, (f (ω i) - m) + N * (m - c) =
        (N : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c) := by
      rw [Finset.sum_sub_distrib]; push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [this, norm_mul, mul_pow, Complex.norm_natCast]
  simp only [h1] at h
  rw [var_eq p hp f m hm, norm_mul, mul_pow, Complex.norm_natCast] at h
  have h5 : ∑ ω : Fin N → Ω, (∏ i, p (ω i)) *
      ((N : ℝ) ^ 2 * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ ω : Fin N → Ω, (∏ i, p (ω i)) *
        ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
  rw [h5] at h
  have h6 : (N : ℝ) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h6
  rw [h]; field_simp; ring
end iid

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section chan
variable {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)

lemma mc_apply (X : Op n) : measChannel E X =
    ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b := by
  simp only [measChannel, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_smul]
  rfl

lemma inv_mc (h : IsUnit (measChannel E)) (X : Op n) :
    measChannelInv E (measChannel E X) = X := by
  have := Ring.inverse_mul_cancel _ h
  exact congrArg (fun f : Module.End ℂ (Op n) => f X) this

lemma mc_inv (h : IsUnit (measChannel E)) (X : Op n) :
    measChannel E (measChannelInv E X) = X := by
  have := Ring.mul_inverse_cancel _ h
  exact congrArg (fun f : Module.End ℂ (Op n) => f X) this

lemma mean_shadow (h : IsUnit (measChannel E)) (X : Op n) :
    ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • shadow E (i, b) = X := by
  conv_rhs => rw [← inv_mc E h X, mc_apply]
  simp only [map_sum, map_smul]
  rfl

lemma U_mul_star (i : ι) : E.mat i * star (E.mat i) = 1 := Matrix.mem_unitaryGroup_iff.mp (E.U i).2
lemma star_mul_U (i : ι) : star (E.mat i) * E.mat i = 1 := Matrix.mem_unitaryGroup_iff'.mp (E.U i).2

lemma diag_sum (i : ι) (X : Op n) : ∑ b, diagEntry E i X b = X.trace := by
  have : ∑ b, diagEntry E i X b = (E.mat i * X * star (E.mat i)).trace := rfl
  rw [this, Matrix.trace_mul_cycle, star_mul_U, one_mul]

lemma diag_sub (i : ι) (X Y : Op n) (b : Bits n) :
    diagEntry E i (X - Y) b = diagEntry E i X b - diagEntry E i Y b := by
  simp [diagEntry, mul_sub, sub_mul]

lemma diag_smul (i : ι) (c : ℂ) (X : Op n) (b : Bits n) :
    diagEntry E i (c • X) b = c * diagEntry E i X b := by
  simp [diagEntry]

lemma diag_psd {R : Op n} (hR : R.PosSemidef) (i : ι) (b : Bits n) :
    0 ≤ (diagEntry E i R b).re ∧ diagEntry E i R b = ((diagEntry E i R b).re : ℂ) := by
  have h : (E.mat i * R * star (E.mat i)).PosSemidef := hR.mul_mul_conjTranspose_same (E.mat i)
  have h2 := h.diag_nonneg (i := b)
  rw [Complex.le_def] at h2
  refine ⟨h2.1, Complex.ext (by simp) ?_⟩
  rw [Complex.ofReal_im]; exact h2.2.symm

/-- outcome expectation written with real weights -/
lemma mean_shadow_re (h : IsUnit (measChannel E)) {R : Op n} (hR : R.PosSemidef) :
    ∑ i, ∑ b, ((E.w.prob i * (diagEntry E i R b).re : ℝ) : ℂ) • shadow E (i, b) = R := by
  conv_rhs => rw [← mean_shadow E h R]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_mul, ← (diag_psd E hR i b).2]

lemma diag_sum_re {R : Op n} (hR : R.PosSemidef) (i : ι) :
    ∑ b, (diagEntry E i R b).re = R.trace.re := by
  rw [← diag_sum E i R, Complex.re_sum]

lemma tr_rot (i : ι) (X : Op n) (b : Bits n) :
    (X * rotProj E i b).trace = diagEntry E i X b := by
  have : (X * rotProj E i b).trace = (E.mat i * X * star (E.mat i) * proj b).trace := by
    rw [rotProj, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [this, proj, diagEntry, Matrix.trace_mul_single]
  simp

lemma mc_self (A B : Op n) : (A * measChannel E B).trace = (measChannel E A * B).trace := by
  rw [mc_apply, mc_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, tr_rot, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.trace_mul_comm (rotProj E i b) B, tr_rot]; ring

lemma inv_self (h : IsUnit (measChannel E)) (A B : Op n) :
    (A * measChannelInv E B).trace = (measChannelInv E A * B).trace := by
  conv_lhs => rw [← mc_inv E h A]
  rw [← mc_self, mc_inv E h]

lemma tr_shadow (h : IsUnit (measChannel E)) (X : Op n) (i : ι) (b : Bits n) :
    (X * shadow E (i, b)).trace = diagEntry E i (measChannelInv E X) b := by
  rw [shadow, inv_self E h, tr_rot]

lemma rot_star (i : ι) (b : Bits n) : star (rotProj E i b) = rotProj E i b := by
  have : star (proj b : Op n) = proj b := by
    ext a c; simp [proj, Matrix.star_apply, Matrix.single_apply, and_comm]
  simp only [rotProj, star_mul, star_star, this, mul_assoc]

lemma diag_star (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i (star X) b = star (diagEntry E i X b) := by
  have : E.mat i * star X * star (E.mat i) = star (E.mat i * X * star (E.mat i)) := by
    simp only [star_mul, star_star, mul_assoc]
  simp only [diagEntry]
  rw [this, Matrix.star_apply]

lemma mc_star (X : Op n) : measChannel E (star X) = star (measChannel E X) := by
  rw [mc_apply, mc_apply]
  simp only [star_sum, star_smul, rot_star, diag_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp

lemma shadow_star (h : IsUnit (measChannel E)) (i : ι) (b : Bits n) :
    star (shadow E (i, b)) = shadow E (i, b) := by
  have h1 : measChannel E (star (shadow E (i, b))) = measChannel E (shadow E (i, b)) := by
    rw [mc_star, shadow, mc_inv E h, rot_star]
  have := congrArg (measChannelInv E) h1
  rwa [inv_mc E h, inv_mc E h] at this

lemma tr_real {A B : Op n} (hA : star A = A) (hB : star B = B) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hA, hB,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp this).symm

/-- the variance hypothesis -/
def VarHyp (CF : ℝ) : Prop :=
  ∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
      snapVar E ρ O ≤ CF * frobSq O

variable {E}

lemma weights_sum {R : Op n} (hR : R.PosSemidef) :
    ∑ ω, snapProb E R ω = R.trace.re := by
  simp only [snapProb]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, diag_sum_re E hR, ← Finset.sum_mul, E.w.sum_eq_one, one_mul]

lemma sm_herm (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) {O : Op n} (hO : star O = O) :
    ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 ≤ (CF + 1) * frobSq O := by
  have h1 := hv ρ hρ O hO
  have hs : ∑ ω, snapProb E ρ ω = 1 := by rw [weights_sum hρ.1, hρ.2]; simp
  have hx : ∀ ω, ‖(O * shadow E ω).trace‖ ^ 2 = snapEstimate E O ω ^ 2 := by
    rintro ⟨i, b⟩
    rw [tr_real hO (shadow_star E h i b), Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hmean : snapMean E ρ O = (O * ρ).trace.re := by
    conv_rhs => rw [← mean_shadow_re E h hρ.1]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [snapMean, Fintype.sum_prod_type]
    rfl
  have hm2 : snapMean E ρ O ^ 2 ≤ frobSq O := by
    rw [hmean]
    have a1 := tr_cs O ρ
    have a2 := fr_state_le hρ.1
    rw [hρ.2] at a2
    have a3 : (O * ρ).trace.re ^ 2 ≤ ‖(O * ρ).trace‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have a4 := fr_nonneg O
    simp at a2
    nlinarith
  have hvar : snapVar E ρ O = ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 - snapMean E ρ O ^ 2 := by
    have : ∀ ω, snapProb E ρ ω * (snapEstimate E O ω - snapMean E ρ O) ^ 2 =
        snapProb E ρ ω * snapEstimate E O ω ^ 2 - 2 * snapMean E ρ O *
          (snapProb E ρ ω * snapEstimate E O ω) + snapProb E ρ ω * snapMean E ρ O ^ 2 := by
      intro ω; ring
    simp only [snapVar, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs]
    have : ∑ ω, snapProb E ρ ω * snapEstimate E O ω = snapMean E ρ O := rfl
    rw [this]; ring
  simp only [hx]
  linarith

lemma sm_state (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (O : Op n) :
    ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 ≤ (CF + 1) * frobSq O := by
  set A : Op n := (1 / 2 : ℂ) • (O + star O) with hA
  set B : Op n := (-Complex.I / 2) • (O - star O) with hB
  have hAs : star A = A := by
    ext a b; simp [hA, Matrix.star_apply]; ring
  have hBs : star B = B := by
    ext a b; simp [hB, Matrix.star_apply]; ring
  have hO : O = A + Complex.I • B := by
    ext a b; simp [hA, hB, Matrix.star_apply]; ring_nf; simp; ring
  have hx : ∀ ω, ‖(O * shadow E ω).trace‖ ^ 2 =
      ‖(A * shadow E ω).trace‖ ^ 2 + ‖(B * shadow E ω).trace‖ ^ 2 := by
    rintro ⟨i, b⟩
    have e : (O * shadow E (i, b)).trace = (A * shadow E (i, b)).trace +
        Complex.I * (B * shadow E (i, b)).trace := by
      conv_lhs => rw [hO]
      rw [add_mul, Matrix.trace_add, Matrix.smul_mul Complex.I B, Matrix.trace_smul, smul_eq_mul]
    rw [e, tr_real hAs (shadow_star E h i b), tr_real hBs (shadow_star E h i b)]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
  simp only [hx, mul_add, Finset.sum_add_distrib]
  have h1 := sm_herm h hv hρ hAs
  have h2 := sm_herm h hv hρ hBs
  have h3 := fr_split O
  rw [← hA, ← hB] at h3
  rw [← h3]; linarith

/-- homogeneous complex second-moment bound -/
lemma sm_psd (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {R : Op n}
    (hR : R.PosSemidef) (O : Op n) :
    ∑ i, ∑ b, E.w.prob i * (diagEntry E i R b).re * ‖(O * shadow E (i, b)).trace‖ ^ 2 ≤
      (CF + 1) * frobSq O * R.trace.re := by
  have ht0 : 0 ≤ R.trace := hR.trace_nonneg
  have htr : R.trace = (R.trace.re : ℂ) := by
    rw [Complex.le_def] at ht0
    exact Complex.ext (by simp) (by simpa using ht0.2.symm)
  have htn : 0 ≤ R.trace.re := by rw [Complex.le_def] at ht0; exact ht0.1
  by_cases h0 : R.trace.re = 0
  · have : R = 0 := by
      rw [← hR.trace_eq_zero_iff, htr, h0]; simp
    subst this
    simp [diagEntry]
  set t := R.trace.re with ht
  have htpos : 0 < t := lt_of_le_of_ne htn (Ne.symm h0)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h0
  have hρ : WildeQIT.IsDensityOperator (((t⁻¹ : ℝ) : ℂ) • R) := by
    refine ⟨hR.smul ?_, ?_⟩
    · rw [Complex.le_def]; simp [htn]
    · rw [Matrix.trace_smul, htr, smul_eq_mul]; push_cast; exact inv_mul_cancel₀ htc
  have h1 := sm_state h hv hρ O
  rw [Fintype.sum_prod_type] at h1
  have h2 : ∀ i b, E.w.prob i * (diagEntry E i R b).re * ‖(O * shadow E (i, b)).trace‖ ^ 2 =
      t * (snapProb E (((t⁻¹ : ℝ) : ℂ) • R) (i, b) * ‖(O * shadow E (i, b)).trace‖ ^ 2) := by
    intro i b
    simp only [snapProb, diag_smul, Complex.re_ofReal_mul]
    field_simp
  simp only [h2, ← Finset.mul_sum]
  calc _ ≤ t * ((CF + 1) * frobSq O) := mul_le_mul_of_nonneg_left h1 htn
    _ = _ := by ring

/-- `E ‖ρ̂ v‖² ≤ (C_F+1) d ‖v‖²` -/
lemma sm_vec (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (v : Bits n → ℂ) :
    ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v) ≤
      (CF + 1) * 2 ^ n * vnormSq v := by
  have h1 : ∀ i b, vnormSq ((shadow E (i, b)).mulVec v) =
      ∑ a, ‖(ketbra v (Pi.single a 1) * shadow E (i, b)).trace‖ ^ 2 := by
    intro i b
    rw [vnormSq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_mul_comm, tr_mul_kb]
    congr 2
    simp [braket, Pi.single_apply]
  have h2 : ∀ a : Bits n, frobSq (ketbra v (Pi.single a 1)) = vnormSq v := by
    intro a
    rw [fr_kb]
    have : vnormSq (Pi.single a (1 : ℂ)) = 1 := by
      simp only [vnormSq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this, mul_one]
  calc _ = ∑ a : Bits n, ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re *
        ‖(ketbra v (Pi.single a 1) * shadow E (i, b)).trace‖ ^ 2 := by
        simp only [h1, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ a : Bits n, (CF + 1) * vnormSq v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := sm_psd h hv hρ.1 (ketbra v (Pi.single a 1))
        rw [h2, hρ.2] at this
        simpa using this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ]
        simp; ring

end chan

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section adj
variable {α : Type} [Fintype α]
lemma bk_adj (A : Matrix α α ℂ) (u v : α → ℂ) :
    braket u (A.mulVec v) = braket ((star A).mulVec u) v := by
  simp only [braket, Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, Finset.sum_mul,
    Matrix.star_apply, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
end adj

section cliff
variable {n : ℕ}

lemma pauli_diag (x z : Bits n) :
    Matrix.diagonal (fun b => pauli (x, z) b b) = pauli (x, z) ∨
    Matrix.diagonal (fun b => pauli (x, z) b b) = 0 := by
  by_cases hx : x = 0
  · left
    subst hx
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      symm
      simp only [pauli, Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
  · right
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, pauli, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have : ¬ (a j = a j + x j) := by
        intro h
        apply hj
        simpa using h
      simp [this]
    · simp [Matrix.diagonal_apply_ne _ hab]

lemma one_qubit (a b c d : Fin 2) :
    ∑ z : Fin 2, ((Complex.I ^ ((a - b).val * z.val))⁻¹ * (-1 : ℂ) ^ (z.val * b.val)) *
      (Complex.I ^ ((a - b).val * z.val) *
        if c = d + (a - b) then (-1 : ℂ) ^ (z.val * d.val) else 0) =
      if c = a ∧ d = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_two] <;> norm_num

lemma single_eq (a b : Bits n) : (Matrix.single a b (1 : ℂ) : Op n) =
    ((2 : ℂ) ^ n)⁻¹ • ∑ z : Bits n, (∏ j, ((Complex.I ^ ((a j - b j).val * (z j).val))⁻¹ *
      (-1 : ℂ) ^ ((z j).val * (b j).val))) • pauli (a - b, z) := by
  ext c d
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli, Matrix.of_apply,
    ← Finset.prod_mul_distrib, Pi.sub_apply]
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun j z => ((Complex.I ^ ((a j - b j).val * z.val))⁻¹ * (-1 : ℂ) ^ (z.val * (b j).val)) *
      (Complex.I ^ ((a j - b j).val * z.val) *
        if c j = d j + (a j - b j) then (-1 : ℂ) ^ (z.val * (d j).val) else 0))).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp only [one_qubit]
  by_cases hcd : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := hcd
    simp
  · have : ∃ j, ¬ (c j = a j ∧ d j = b j) := by
      by_contra hcon
      push Not at hcon
      exact hcd ⟨funext fun j => (hcon j).1, funext fun j => (hcon j).2⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj]), mul_zero]
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact hcd ⟨rfl, rfl⟩

lemma pauli_ext {f g : Op n →ₗ[ℂ] Op n} (h : ∀ l, f (pauli l) = g (pauli l)) : f = g := by
  have h1 : ∀ a b (c : ℂ), f (Matrix.single a b c) = g (Matrix.single a b c) := by
    intro a b c
    have : (Matrix.single a b c : Op n) = c • Matrix.single a b 1 := by simp [Matrix.smul_single]
    rw [this, map_smul, map_smul, single_eq]
    simp only [map_smul, map_sum, h]
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, h1]

variable {ι : Type} [Fintype ι] (E : Primitive n ι)

/-- one-basis dephasing `X ↦ U†Δ(UXU†)U` -/
noncomputable def Phi (i : ι) : Op n →ₗ[ℂ] Op n :=
  ∑ b, (diagFunctional E i b).smulRight (rotProj E i b)

lemma Phi_apply (i : ι) (X : Op n) :
    Phi E i X = ∑ b, diagEntry E i X b • rotProj E i b := by
  simp only [Phi, LinearMap.sum_apply, LinearMap.smulRight_apply]; rfl

lemma Phi_diag (i : ι) (X : Op n) :
    Phi E i X = star (E.mat i) * Matrix.diagonal (diagEntry E i X) * E.mat i := by
  have : Matrix.diagonal (diagEntry E i X) = ∑ b, diagEntry E i X b • (proj b : Op n) := by
    ext a c
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, Matrix.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hac : a = c
    · subst hac; simp
    · rw [if_neg hac]; symm
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]; · simp
      rintro ⟨rfl, rfl⟩; exact hac rfl
  rw [Phi_apply, this, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma Phi_pauli (i : ι) (hi : IsClifford (E.U i)) (l : Bits n × Bits n) :
    Phi E i (pauli l) = pauli l ∨ Phi E i (pauli l) = 0 := by
  obtain ⟨mu, hmu⟩ := hi l
  have hback : star (E.mat i) * (E.mat i * pauli l * star (E.mat i)) * E.mat i = pauli l := by
    calc _ = (star (E.mat i) * E.mat i) * pauli l * (star (E.mat i) * E.mat i) := by
          simp only [mul_assoc]
      _ = _ := by rw [star_mul_U, one_mul, mul_one]
  have hd : Matrix.diagonal (diagEntry E i (pauli l)) = E.mat i * pauli l * star (E.mat i) ∨
      Matrix.diagonal (diagEntry E i (pauli l)) = 0 := by
    have e : diagEntry E i (pauli l) = fun b => (E.mat i * pauli l * star (E.mat i)) b b := rfl
    rw [e]
    have hm : E.mat i * pauli l * star (E.mat i) = pauli mu ∨
      E.mat i * pauli l * star (E.mat i) = -pauli mu := hmu
    rcases hm with hm | hm <;> rw [hm]
    · exact pauli_diag mu.1 mu.2
    · have : Matrix.diagonal (fun b => (-pauli mu : Op n) b b) =
          -Matrix.diagonal (fun b => pauli mu b b) := by
        ext a c; by_cases h : a = c
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [this]
      rcases pauli_diag mu.1 mu.2 with h | h
      · left; exact congrArg Neg.neg h
      · right; have h' : Matrix.diagonal (fun b => pauli mu b b) = 0 := h
        rw [h', neg_zero]
  rw [Phi_diag]
  rcases hd with h | h <;> rw [h]
  · left; exact hback
  · right; simp

lemma mc_eq_Phi (X : Op n) : measChannel E X = ∑ i, (E.w.prob i : ℂ) • Phi E i X := by
  rw [mc_apply]
  simp only [Phi_apply, Finset.smul_sum, smul_smul]

variable {E}

lemma mc_pauli (hCl : IsCliffordPrimitive E) (l : Bits n × Bits n) :
    ∃ c : ℂ, measChannel E (pauli l) = c • pauli l := by
  classical
  refine ⟨∑ i, (E.w.prob i : ℂ) * (if Phi E i (pauli l) = pauli l then 1 else 0), ?_⟩
  rw [mc_eq_Phi, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (E.w.nonneg i).lt_or_eq with hi | hi
  · split_ifs with h
    · rw [h, mul_one]
    · rw [(Phi_pauli E i (hCl i hi) l).resolve_left h]; simp
  · simp [← hi]

lemma Phi_mc (hCl : IsCliffordPrimitive E) (i : ι) (hi : 0 < E.w.prob i) (X : Op n) :
    Phi E i (measChannel E X) = measChannel E (Phi E i X) := by
  have : (Phi E i).comp (measChannel E) = (measChannel E : Op n →ₗ[ℂ] Op n).comp (Phi E i) := by
    apply pauli_ext
    intro l
    obtain ⟨c, hc⟩ := mc_pauli hCl l
    simp only [LinearMap.comp_apply]
    rcases Phi_pauli E i (hCl i hi) l with h | h
    · rw [hc, map_smul, h, hc]
    · rw [hc, map_smul, h]; simp
  exact congrArg (fun f : Op n →ₗ[ℂ] Op n => f X) this

lemma Phi_inv (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) (i : ι)
    (hi : 0 < E.w.prob i) (X : Op n) :
    measChannelInv E (Phi E i X) = Phi E i (measChannelInv E X) := by
  conv_lhs => rw [← mc_inv E h X, Phi_mc hCl i hi, inv_mc E h]

lemma vn_unitary (A : Op n) (hA : star A * A = 1) (v : Bits n → ℂ) :
    vnormSq (A.mulVec v) = vnormSq v := by
  have h : (vnormSq (A.mulVec v) : ℂ) = vnormSq v := by
    rw [← bk_self, ← bk_self]
    rw [bk_adj, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  exact_mod_cast h

lemma diag_kb (i : ι) (v : Bits n → ℂ) (b : Bits n) :
    diagEntry E i (ketbra v v) b = ((‖(E.mat i).mulVec v b‖ ^ 2 : ℝ) : ℂ) := by
  have : E.mat i * ketbra v v * star (E.mat i) =
      ketbra ((E.mat i).mulVec v) ((E.mat i).mulVec v) := by
    rw [ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ketbra, Matrix.star_mulVec]; rfl
  rw [diagEntry, this, ketbra, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj']
  push_cast; rfl

/-- the conditional mean of a basis -/
noncomputable def Dbar (E : Primitive n ι) (X : Op n) (i : ι) : Op n :=
  ∑ b, diagEntry E i X b • shadow E (i, b)

lemma Dbar_eq (X : Op n) (i : ι) : Dbar E X i = measChannelInv E (Phi E i X) := by
  rw [Phi_apply, map_sum]; simp only [map_smul]; rfl

lemma Dbar_mean (h : IsUnit (measChannel E)) (X : Op n) :
    ∑ i, (E.w.prob i : ℂ) • Dbar E X i = X := by
  conv_rhs => rw [← mean_shadow E h X]
  simp only [Dbar, Finset.smul_sum, smul_smul]

lemma Dbar_vec (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) (X : Op n)
    (i : ι) (hi : 0 < E.w.prob i) (v : Bits n → ℂ) :
    vnormSq ((Dbar E X i).mulVec v) =
      ∑ b, (diagEntry E i (ketbra v v) b).re * ‖(X * shadow E (i, b)).trace‖ ^ 2 := by
  rw [Dbar_eq, Phi_inv hCl h i hi, Phi_diag, mul_assoc, ← Matrix.mulVec_mulVec,
    vn_unitary _ (by rw [star_star]; exact U_mul_star E i), ← Matrix.mulVec_mulVec]
  simp only [vnormSq]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_diagonal, diag_kb, tr_shadow E h, Complex.ofReal_re, norm_mul, mul_pow,
    mul_comm]

lemma Dbar_bound (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) (X : Op n) (v : Bits n → ℂ) :
    ∑ i, E.w.prob i * vnormSq ((Dbar E X i).mulVec v) ≤ (CF + 1) * frobSq X * vnormSq v := by
  have h1 := sm_psd h hv (kb_psd v) X
  rw [kb_trace, bk_self, Complex.ofReal_re] at h1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (E.w.nonneg i).lt_or_eq with hi | hi
  · rw [Dbar_vec hCl h X i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp [← hi]

lemma Dbar_var (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) (X : Op n) (v : Bits n → ℂ) :
    ∑ i, E.w.prob i * vnormSq ((Dbar E X i - X).mulVec v) ≤ (CF + 1) * frobSq X * vnormSq v := by
  refine le_trans ?_ (Dbar_bound hCl h hv X v)
  simp only [vnormSq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i a => E.w.prob i * ‖(Dbar E X i).mulVec v a‖ ^ 2)]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm : ∑ i, (E.w.prob i : ℂ) * (Dbar E X i).mulVec v a = X.mulVec v a := by
    conv_rhs => rw [← Dbar_mean h X, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec]; rfl
  have := var_eq E.w.prob E.w.sum_eq_one (fun i => (Dbar E X i).mulVec v a) _ hm
  simp only [Matrix.sub_mulVec, Pi.sub_apply]
  rw [this]
  have := sq_nonneg ‖X.mulVec v a‖
  linarith

end cliff

section shots
variable {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι}

lemma freq_sum {S : ℕ} (bs : Fin S → Bits n) (G : Bits n → ℂ) :
    ∑ z, ((empFreq bs z : ℝ) : ℂ) * G z = ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, G (bs k) := by
  have h : ∑ k, G (bs k) = ∑ z, ((Finset.univ.filter fun a => bs a = z).card : ℂ) * G z := by
    rw [← Finset.sum_fiberwise Finset.univ bs (fun k => G (bs k))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => G z)
      (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [empFreq]; push_cast; ring

lemma shots_one {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (i : ι) :
    ∑ b, (diagEntry E i ρ b).re = 1 := by
  rw [diag_sum_re E hρ.1, hρ.2]; simp

/-- mean of the residual (entrywise, in any linear functional form) -/
lemma res_mean {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (σ : Op n) (i : ι) {S : ℕ}
    (hS : 1 ≤ S) :
    ∑ bs : Fin S → Bits n, ((shotsWeight E ρ i bs : ℝ) : ℂ) • residual E σ i (empFreq bs) =
      Dbar E (ρ - σ) i := by
  ext a c
  have hr : ∀ bs : Fin S → Bits n, residual E σ i (empFreq bs) a c =
      ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, shadow E (i, bs k) a c -
        ∑ z, diagEntry E i σ z * shadow E (i, z) a c := by
    intro bs
    rw [← freq_sum bs (fun z => shadow E (i, z) a c)]
    simp only [ShadowBootstrap.residual, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
  have h1 := iid_mean (fun b => (diagEntry E i ρ b).re) (shots_one hρ i)
    (fun b => shadow E (i, b) a c) S hS
  have h2 := iid_one (fun b => (diagEntry E i ρ b).re) (shots_one hρ i) S
  have h2' : ∑ bs : Fin S → Bits n, ((shotsWeight E ρ i bs : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; simp only [shotsWeight]; rw [h2]; simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hr, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, h2', one_mul]
  simp only [shotsWeight]
  rw [h1]
  simp only [Dbar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diag_sub, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (diag_psd E hρ.1 i b).2]

/-- the key second-moment bound on vectors -/
lemma res_key (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (σ : Op n) {S : ℕ}
    (hS : 1 ≤ S) (v : Bits n → ℂ) :
    ∑ i, ∑ bs : Fin S → Bits n, E.w.prob i * shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) ≤
      (CF + 1) * (frobSq (ρ - σ) + 2 ^ n / S) * vnormSq v := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have step : ∀ i, ∑ bs : Fin S → Bits n, shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) ≤
      vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ b, (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v) := by
    intro i
    have hr : ∀ (bs : Fin S → Bits n) a, (residual E σ i (empFreq bs) - (ρ - σ)).mulVec v a =
        ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, (shadow E (i, bs k)).mulVec v a -
          (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) := by
      intro bs a
      rw [← freq_sum bs (fun z => (shadow E (i, z)).mulVec v a)]
      simp only [ShadowBootstrap.residual, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      ring
    have hD : ∀ a, (Dbar E (ρ - σ) i - (ρ - σ)).mulVec v a =
        ∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a -
          (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) := by
      intro a
      simp only [Dbar, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diag_sub, sub_mul, Finset.sum_sub_distrib]
      have : ∀ b, ((diagEntry E i ρ b).re : ℂ) = diagEntry E i ρ b :=
        fun b => (diag_psd E hρ.1 i b).2.symm
      simp only [this]; ring
    simp only [vnormSq, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b a => 1 / (S : ℝ) *
      ((diagEntry E i ρ b).re * ‖(shadow E (i, b)).mulVec v a‖ ^ 2)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hr, hD]
    have := iid_var (fun b => (diagEntry E i ρ b).re) (shots_one hρ i)
      (fun b => (shadow E (i, b)).mulVec v a) _
      (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) rfl S hS
    simp only [shotsWeight]
    rw [this, ← Finset.mul_sum]
    have h3 : 0 ≤ 1 / (S : ℝ) *
        ‖∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a‖ ^ 2 := by positivity
    linarith [mul_sub (1 / (S : ℝ)) (∑ b, (diagEntry E i ρ b).re * ‖(shadow E (i, b)).mulVec v a‖ ^ 2)
      (‖∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a‖ ^ 2)]
  calc _ = ∑ i, E.w.prob i * ∑ bs : Fin S → Bits n, shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_; ring
    _ ≤ ∑ i, E.w.prob i * (vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ b, (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (E.w.nonneg i)
    _ = ∑ i, E.w.prob i * vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re *
          vnormSq ((shadow E (i, b)).mulVec v) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ (CF + 1) * frobSq (ρ - σ) * vnormSq v + 1 / S * ((CF + 1) * 2 ^ n * vnormSq v) :=
        add_le_add (Dbar_var hCl h hv _ v)
          (mul_le_mul_of_nonneg_left (sm_vec h hv hρ v) (by positivity))
    _ = _ := by field_simp

end shots

end

section

namespace TL
abbrev Q := Fin 2 × Fin 2

/-- one-qubit Pauli entry -/
noncomputable def p1 (l : Q) (a b : Fin 2) : ℂ :=
  Complex.I ^ (l.1.val * l.2.val) * if a = b + l.1 then (-1 : ℂ) ^ (l.2.val * b.val) else 0

/-- one-qubit commutation sign -/
def sg1 (l m : Q) : ℝ := (-1) ^ (l.1.val * m.2.val + l.2.val * m.1.val)

/-- one-qubit characters of the six pairings -/
noncomputable def ch1 (s : Fin 6) (l m : Q) : ℝ :=
  match s with
  | 0 => if l = 0 ∧ m = 0 then 4 else 0
  | 1 => if l = 0 then 2 else 0
  | 2 => if m = 0 then 2 else 0
  | 3 => if l = m then 2 else 0
  | 4 => 1
  | 5 => sg1 l m

def tA (s : Fin 6) : Bool := s = 0 ∨ s = 1
def tB (s : Fin 6) : Bool := s = 0 ∨ s = 2
def wt (t : Bool) (l : Q) : ℝ := if t then (if l = 0 then 4 else 0) else 2

lemma wt_nonneg (t : Bool) (l : Q) : 0 ≤ wt t l := by
  unfold wt; split_ifs <;> norm_num

noncomputable def vn {n : ℕ} (u : (Fin n → Fin 2) → ℂ) : ℝ := ∑ a, ‖u a‖ ^ 2
noncomputable def G {n : ℕ} (t : Fin n → Bool) (α : (Fin n → Q) → ℂ) : ℝ :=
  ∑ l, ‖α l‖ ^ 2 * ∏ i, wt (t i) (l i)

noncomputable def qf {n : ℕ} (s : Fin n → Fin 6) (u v : (Fin n → Fin 2) → ℂ)
    (α β : (Fin n → Q) → ℂ) : ℂ :=
  ∑ l, ∑ m, ∑ a, ∑ b : Fin n → Fin 2, ∑ c, α l * β m * ((∏ i, ch1 (s i) (l i) (m i) : ℝ) : ℂ) *
    (star (v a) * (∏ i, p1 (l i) (a i) (b i)) * (∏ i, p1 (m i) (b i) (c i)) * u c)

lemma G_nonneg {n : ℕ} (t : Fin n → Bool) (α : (Fin n → Q) → ℂ) : 0 ≤ G t α :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => wt_nonneg _ _)
lemma vn_nonneg {n : ℕ} (u : (Fin n → Fin 2) → ℂ) : 0 ≤ vn u :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma sum_cons {X M : Type} [Fintype X] [AddCommMonoid M] {n : ℕ} (F : (Fin (n + 1) → X) → M) :
    ∑ w, F w = ∑ x : X, ∑ w' : Fin n → X, F (Fin.cons x w') := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

section bil
variable {n : ℕ} (s : Fin n → Fin 6) (u v : (Fin n → Fin 2) → ℂ)

lemma qf_eq (α β : (Fin n → Q) → ℂ) : qf s u v α β = ∑ l, ∑ m, α l * β m *
    (∑ a, ∑ b : Fin n → Fin 2, ∑ c, ((∏ i, ch1 (s i) (l i) (m i) : ℝ) : ℂ) *
    (star (v a) * (∏ i, p1 (l i) (a i) (b i)) * (∏ i, p1 (m i) (b i) (c i)) * u c)) := by
  simp only [qf, Finset.mul_sum, mul_assoc]

lemma qf_bil {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : κ → ℂ) (g : κ' → ℂ)
    (α : κ → (Fin n → Q) → ℂ) (β : κ' → (Fin n → Q) → ℂ) :
    qf s u v (fun l => ∑ i, f i * α i l) (fun m => ∑ j, g j * β j m) =
      ∑ i, ∑ j, f i * g j * qf s u v (α i) (β j) := by
  simp only [qf_eq]
  generalize hK : (fun (l m : Fin n → Q) => ∑ a, ∑ b : Fin n → Fin 2, ∑ c, ((∏ i, ch1 (s i) (l i) (m i) : ℝ) : ℂ) *
    (star (v a) * (∏ i, p1 (l i) (a i) (b i)) * (∏ i, p1 (m i) (b i) (c i)) * u c)) = K
  have hK' : ∀ l m, (∑ a, ∑ b : Fin n → Fin 2, ∑ c, ((∏ i, ch1 (s i) (l i) (m i) : ℝ) : ℂ) *
    (star (v a) * (∏ i, p1 (l i) (a i) (b i)) * (∏ i, p1 (m i) (b i) (c i)) * u c)) = K l m := by
    intro l m; rw [← hK]
  simp only [hK']
  calc _ = ∑ l, ∑ m, ∑ i, ∑ j, f i * g j * (α i l * β j m * K l m) := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ l, ∑ m, f i * g j * (α i l * β j m * K l m) := by
        have := Finset.sum_comm (s := (Finset.univ : Finset ((Fin n → Q) × (Fin n → Q))))
          (t := (Finset.univ : Finset (κ × κ')))
          (f := fun p q => f q.1 * g q.2 * (α q.1 p.1 * β q.2 p.2 * K p.1 p.2))
        simpa only [Fintype.sum_prod_type] using this
    _ = _ := by simp only [Finset.mul_sum]
end bil

/-- peeling the first qubit -/
lemma qf_cons {n : ℕ} (s : Fin (n + 1) → Fin 6) (u v : (Fin (n + 1) → Fin 2) → ℂ)
    (α β : (Fin (n + 1) → Q) → ℂ) : qf s u v α β =
    ∑ l : Q, ∑ m : Q, ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      ((ch1 (s 0) l m : ℝ) : ℂ) * p1 l a b * p1 m b c *
        qf (fun i => s i.succ) (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x))
          (fun x => α (Fin.cons l x)) (fun x => β (Fin.cons m x)) := by
  have key : ∀ (l m : Q) (l' m' : Fin n → Q), (∑ a, ∑ b : Fin (n+1) → Fin 2, ∑ c, α (Fin.cons l l') * β (Fin.cons m m') *
      ((∏ i, ch1 (s i) ((Fin.cons l l' : Fin (n+1) → Q) i) ((Fin.cons m m' : Fin (n+1) → Q) i) : ℝ) : ℂ) *
      (star (v a) * (∏ i, p1 ((Fin.cons l l' : Fin (n+1) → Q) i) (a i) (b i)) *
        (∏ i, p1 ((Fin.cons m m' : Fin (n+1) → Q) i) (b i) (c i)) * u c)) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ a' : Fin n → Fin 2, ∑ b' : Fin n → Fin 2,
        ∑ c' : Fin n → Fin 2, ((ch1 (s 0) l m : ℝ) : ℂ) * p1 l a b * p1 m b c *
        (α (Fin.cons l l') * β (Fin.cons m m') * ((∏ i : Fin n, ch1 (s i.succ) (l' i) (m' i) : ℝ) : ℂ) *
          (star (v (Fin.cons a a')) * (∏ i, p1 (l' i) (a' i) (b' i)) *
            (∏ i, p1 (m' i) (b' i) (c' i)) * u (Fin.cons c c'))) := by
    intro l m l' m'
    rw [sum_cons]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sum_cons (X := Fin 2)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 : ∀ (H : (Fin n → Fin 2) → (Fin n → Fin 2) → Fin 2 → (Fin n → Fin 2) → ℂ),
        ∑ a', ∑ b', ∑ c, ∑ c', H a' b' c c' = ∑ c, ∑ a', ∑ b', ∑ c', H a' b' c c' := by
      intro H
      have := Finset.sum_comm (s := (Finset.univ : Finset ((Fin n → Fin 2) × (Fin n → Fin 2))))
        (t := (Finset.univ : Finset (Fin 2))) (f := fun p c => ∑ c', H p.1 p.2 c c')
      simpa only [Fintype.sum_prod_type] using this
    rw [h3]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    push_cast; ring
  rw [qf, sum_cons]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [sum_cons (X := Q)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [key]
  simp only [qf, Finset.mul_sum]
  have h5 : ∀ (H : (Fin n → Q) → (Fin n → Q) → Fin 2 → Fin 2 → Fin 2 → ℂ),
      ∑ l', ∑ m', ∑ a, ∑ b, ∑ c, H l' m' a b c = ∑ a, ∑ b, ∑ c, ∑ l', ∑ m', H l' m' a b c := by
    intro H
    have := Finset.sum_comm (s := (Finset.univ : Finset ((Fin n → Q) × (Fin n → Q))))
      (t := (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)))
      (f := fun p q => H p.1 p.2 q.1 q.2.1 q.2.2)
    simpa only [Fintype.sum_prod_type] using this
  rw [h5]

lemma vn_cons {n : ℕ} (u : (Fin (n + 1) → Fin 2) → ℂ) :
    vn u = ∑ c : Fin 2, vn (fun x => u (Fin.cons c x)) := by rw [vn, sum_cons]; rfl

lemma G_cons {n : ℕ} (t : Fin (n + 1) → Bool) (α : (Fin (n + 1) → Q) → ℂ) :
    G t α = ∑ l : Q, wt (t 0) l * G (fun i => t i.succ) (fun x => α (Fin.cons l x)) := by
  rw [G, sum_cons]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

/-- rotation to matrix entries -/
noncomputable def rt {n : ℕ} (α : (Fin (n + 1) → Q) → ℂ) (j k : Fin 2) : (Fin n → Q) → ℂ :=
  fun x => ∑ l : Q, p1 l j k * α (Fin.cons l x)

lemma par4 (x : Q → ℂ) : ∑ j : Fin 2, ∑ k : Fin 2, ‖∑ l : Q, p1 l j k * x l‖ ^ 2 =
    2 * ∑ l, ‖x l‖ ^ 2 := by
  have h : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have := parallelogram_law_with_norm ℝ a b
    nlinarith [this]
  have h1 := h (x (0,0)) (x (0,1))
  have h2 := h (x (1,0)) (Complex.I * x (1,1))
  rw [norm_mul, Complex.norm_I, one_mul] at h2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, p1]
  simp
  rw [show x (1,0) + -(Complex.I * x (1,1)) = x (1,0) - Complex.I * x (1,1) by ring,
    show x (0,0) + -x (0,1) = x (0,0) - x (0,1) by ring]
  linarith

lemma G_rt {n : ℕ} (t : Fin (n + 1) → Bool) (ht : t 0 = false) (α : (Fin (n + 1) → Q) → ℂ) :
    ∑ j, ∑ k, G (fun i => t i.succ) (rt α j k) = G t α := by
  rw [G_cons, ht]
  simp only [G, wt, Bool.false_eq_true, if_false]
  rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset Q))]
  simp only [← Finset.sum_mul]
  have := Finset.sum_comm (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
    (t := (Finset.univ : Finset (Fin n → Q)))
    (f := fun p x => ‖rt α p.1 p.2 x‖ ^ 2 * ∏ i : Fin n, wt (t i.succ) (x i))
  simp only [Fintype.sum_prod_type (α₁ := Fin 2)] at this
  simp only [wt] at this
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := par4 (fun l => α (Fin.cons l x))
  simp only [← Finset.sum_mul]
  rw [← mul_assoc, ← h]; rfl

lemma G_tr {n : ℕ} (t : Fin (n + 1) → Bool) (ht : t 0 = true) (α : (Fin (n + 1) → Q) → ℂ) :
    G (fun i => t i.succ) (fun x => rt α 0 0 x + rt α 1 1 x) = G t α := by
  rw [G_cons, ht]
  rw [Finset.sum_eq_single (0 : Q)]
  · simp only [wt, if_true, G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : rt α 0 0 x + rt α 1 1 x = 2 * α (Fin.cons (0 : Q) x) := by
      simp only [rt, Fintype.sum_prod_type, Fin.sum_univ_two, p1]
      simp
      change _ = 2 * α (Fin.cons (0,0) x)
      ring
    rw [this, norm_mul, mul_pow]; norm_num; ring
  · intro l _ hl; simp [wt, hl]
  · simp

lemma cs2 {X : Type} [Fintype X] (f g : X → ℝ) : (∑ x, f x * g x) ^ 2 ≤ (∑ x, f x ^ 2) * ∑ x, g x ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- contraction estimate for the open pairing -/
lemma con4 (U V : Fin 2 → ℝ) (A B : Fin 2 → Fin 2 → ℝ) :
    (∑ a, ∑ c, (U c * V a) * ∑ b, A a b * B b c) ^ 2 ≤
      (∑ c, U c ^ 2) * (∑ a, V a ^ 2) * (∑ a, ∑ b, A a b ^ 2) * (∑ a, ∑ b, B a b ^ 2) := by
  have h1 := cs2 (X := Fin 2 × Fin 2) (fun p => U p.2 * V p.1) (fun p => ∑ b, A p.1 b * B b p.2)
  simp only [Fintype.sum_prod_type] at h1
  refine h1.trans ?_
  have h2 : ∑ a, ∑ c, (U c * V a) ^ 2 = (∑ c, U c ^ 2) * (∑ a, V a ^ 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]; simp only [mul_pow]
  have h3 : ∑ a, ∑ c, (∑ b, A a b * B b c) ^ 2 ≤ (∑ a, ∑ b, A a b ^ 2) * (∑ a, ∑ b, B a b ^ 2) := by
    calc _ ≤ ∑ a, ∑ c, (∑ b, A a b ^ 2) * ∑ b, B b c ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => cs2 _ _
      _ = _ := by
          rw [Finset.sum_comm (f := fun a b => B a b ^ 2), Finset.sum_mul_sum]
  rw [h2, mul_assoc (_ * _)]
  refine mul_le_mul_of_nonneg_left h3 (by positivity)

lemma con3 (U V : Fin 2 → ℝ) (A B : Fin 2 → Fin 2 → ℝ) :
    (∑ a, (U a * V a) * ∑ j, ∑ k, A j k * B k j) ^ 2 ≤
      (∑ c, U c ^ 2) * (∑ a, V a ^ 2) * (∑ a, ∑ b, A a b ^ 2) * (∑ a, ∑ b, B a b ^ 2) := by
  rw [← Finset.sum_mul, mul_pow, mul_assoc (_ * _)]
  have h1 := cs2 (X := Fin 2 × Fin 2) (fun p => A p.1 p.2) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at h1
  rw [Finset.sum_comm (f := fun j k => B k j ^ 2)] at h1
  exact mul_le_mul (cs2 _ _) h1 (by positivity) (by positivity)

lemma con1 (U V : Fin 2 → ℝ) (A : ℝ) (B : Fin 2 → Fin 2 → ℝ) :
    (∑ a, ∑ c, (U c * V a) * (A * B a c)) ^ 2 ≤
      (∑ c, U c ^ 2) * (∑ a, V a ^ 2) * A ^ 2 * (∑ a, ∑ b, B a b ^ 2) := by
  have h1 := cs2 (X := Fin 2 × Fin 2) (fun p => U p.2 * V p.1) (fun p => A * B p.1 p.2)
  simp only [Fintype.sum_prod_type] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : ∑ a, ∑ c, (U c * V a) ^ 2 = (∑ c, U c ^ 2) * (∑ a, V a ^ 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]; simp only [mul_pow]
  rw [h2]; simp only [mul_pow, ← Finset.mul_sum]; ring

lemma con0 (U V : Fin 2 → ℝ) (A B : ℝ) :
    (∑ a, (U a * V a) * (A * B)) ^ 2 ≤ (∑ c, U c ^ 2) * (∑ a, V a ^ 2) * A ^ 2 * B ^ 2 := by
  rw [← Finset.sum_mul, mul_pow, mul_pow, mul_assoc (_ * _)]
  exact mul_le_mul_of_nonneg_right (cs2 _ _) (by positivity)
end TL

end

section

namespace TL

lemma swap22 {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [AddCommMonoid M]
    (f : α → β → γ → δ → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have := Finset.sum_comm (s := (Finset.univ : Finset (α × β))) (t := (Finset.univ : Finset (γ × δ)))
    (f := fun p q => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

noncomputable def tr1 (l : Q) : ℂ := p1 l 0 0 + p1 l 1 1

lemma k0 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 0 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    if a = c then tr1 l * tr1 m else 0 := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases c <;>
    simp [ch1, p1, tr1, Prod.ext_iff] <;> ring
lemma k1 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 1 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    tr1 l * p1 m a c := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases c <;>
    simp [ch1, p1, tr1, Prod.ext_iff] <;> ring
lemma k2 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 2 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    p1 l a c * tr1 m := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases c <;>
    simp [ch1, p1, tr1, Prod.ext_iff] <;> ring
lemma k3 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 3 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    if a = c then ∑ j, ∑ k, p1 l j k * p1 m k j else 0 := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases c <;>
    simp only [Fin.sum_univ_two, ch1, p1] <;> simp [Prod.ext_iff] <;>
    (try linear_combination (-2 : ℂ) * Complex.I_mul_I) <;> norm_num
lemma k4 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 4 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    ∑ b, p1 l a b * p1 m b c := by simp [ch1]
lemma k5 (l m : Q) (a c : Fin 2) : ∑ b, ((ch1 5 l m : ℝ) : ℂ) * p1 l a b * p1 m b c =
    ∑ b, p1 l b c * p1 m a b := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases c <;>
    simp [ch1, p1, tr1, Prod.ext_iff, Fin.sum_univ_two, sg1]

noncomputable def trc {n : ℕ} (α : (Fin (n + 1) → Q) → ℂ) : (Fin n → Q) → ℂ :=
  fun x => ∑ l : Q, tr1 l * α (Fin.cons l x)

lemma trc_eq {n : ℕ} (α : (Fin (n + 1) → Q) → ℂ) : trc α = fun x => rt α 0 0 x + rt α 1 1 x := by
  funext x; simp only [trc, rt, tr1, add_mul, Finset.sum_add_distrib]

lemma qf_cons' {n : ℕ} (s : Fin (n + 1) → Fin 6) (u v : (Fin (n + 1) → Fin 2) → ℂ)
    (α β : (Fin (n + 1) → Q) → ℂ) : qf s u v α β =
    ∑ a : Fin 2, ∑ c : Fin 2, ∑ l : Q, ∑ m : Q,
      (∑ b, ((ch1 (s 0) l m : ℝ) : ℂ) * p1 l a b * p1 m b c) *
        qf (fun i => s i.succ) (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x))
          (fun x => α (Fin.cons l x)) (fun x => β (Fin.cons m x)) := by
  rw [qf_cons]
  refine Eq.trans ?_ (swap22 _)
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]

/-- norm form of the induction hypothesis -/
lemma sq_form {z : ℂ} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ‖z‖ ^ 2 ≤ a * b * c * d) : ‖z‖ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt c * Real.sqrt d) := by
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul hc, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  calc _ ≤ _ := h
    _ = _ := by ring

theorem main_bound {n : ℕ} (s : Fin n → Fin 6) (u v : (Fin n → Fin 2) → ℂ)
    (α β : (Fin n → Q) → ℂ) : ‖qf s u v α β‖ ^ 2 ≤
      vn u * vn v * G (fun i => tA (s i)) α * G (fun i => tB (s i)) β := by
  induction n with
  | zero =>
    simp only [qf, vn, G, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [Complex.ofReal_one, mul_one, norm_mul, norm_star]
    apply le_of_eq
    have : ∀ f : (Fin 0 → Fin 2), f = default := fun f => Subsingleton.elim _ _
    simp only [this]
    ring
  | succ n ih =>
    set s' : Fin n → Fin 6 := fun i => s i.succ with hs'
    set U : Fin 2 → ℝ := fun c => Real.sqrt (vn (fun x => u (Fin.cons c x))) with hU
    set V : Fin 2 → ℝ := fun c => Real.sqrt (vn (fun x => v (Fin.cons c x))) with hV
    have hUs : ∑ c, U c ^ 2 = vn u := by
      rw [vn_cons]; exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (vn_nonneg _)
    have hVs : ∑ c, V c ^ 2 = vn v := by
      rw [vn_cons]; exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (vn_nonneg _)
    have IH : ∀ a c α' β', ‖qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x)) α' β'‖ ≤
        (U c * V a) * (Real.sqrt (G (fun i => tA (s' i)) α') * Real.sqrt (G (fun i => tB (s' i)) β')) :=
      fun a c α' β' => sq_form (vn_nonneg _) (vn_nonneg _) (G_nonneg _ _) (ih s' _ _ α' β')
    have hAf : tA (s 0) = false → ∑ j, ∑ k, Real.sqrt (G (fun i => tA (s' i)) (rt α j k)) ^ 2 =
        G (fun i => tA (s i)) α := by
      intro h; rw [← G_rt _ h]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Real.sq_sqrt (G_nonneg _ _)
    have hBf : tB (s 0) = false → ∑ j, ∑ k, Real.sqrt (G (fun i => tB (s' i)) (rt β j k)) ^ 2 =
        G (fun i => tB (s i)) β := by
      intro h; rw [← G_rt _ h]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Real.sq_sqrt (G_nonneg _ _)
    have hAt : tA (s 0) = true → Real.sqrt (G (fun i => tA (s' i)) (trc α)) ^ 2 =
        G (fun i => tA (s i)) α := by
      intro h; rw [Real.sq_sqrt (G_nonneg _ _), trc_eq]; exact G_tr (fun i => tA (s i)) h α
    have hBt : tB (s 0) = true → Real.sqrt (G (fun i => tB (s' i)) (trc β)) ^ 2 =
        G (fun i => tB (s i)) β := by
      intro h; rw [Real.sq_sqrt (G_nonneg _ _), trc_eq]; exact G_tr (fun i => tB (s i)) h β
    rw [qf_cons', ← hUs, ← hVs]
    change ‖∑ a : Fin 2, ∑ c : Fin 2, ∑ l : Q, ∑ m : Q,
      (∑ b, ((ch1 (s 0) l m : ℝ) : ℂ) * p1 l a b * p1 m b c) *
        qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x))
          (fun x => α (Fin.cons l x)) (fun x => β (Fin.cons m x))‖ ^ 2 ≤ _
    generalize hs0 : s 0 = s0 at *
    fin_cases s0
    · -- e
      rw [← hAt rfl, ← hBt rfl]
      refine le_trans ?_ (con0 U V _ _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have : ∀ a, (∑ c : Fin 2, ∑ l : Q, ∑ m : Q,
          (∑ b, ((ch1 0 l m : ℝ) : ℂ) * p1 l a b * p1 m b c) *
          qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x))
          (fun x => α (Fin.cons l x)) (fun x => β (Fin.cons m x))) =
          qf s' (fun x => u (Fin.cons a x)) (fun x => v (Fin.cons a x)) (trc α) (trc β) := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp only [k0, if_true]
          exact (qf_bil _ _ _ _ _ _ _).symm
        · intro c _ hc
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
          rw [k0, if_neg hc.symm, zero_mul]
        · simp
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      exact (congrArg norm (this a)).trans_le (IH _ _ _ _)
    · rw [← hAt rfl, ← hBf rfl]
      refine le_trans ?_ (con1 U V _ _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      refine le_trans (le_of_eq (congrArg norm ?_)) (IH a c (trc α) (rt β a c))
      refine Eq.trans ?_ (qf_bil _ _ _ _ _ _ _).symm
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
        congrArg (· * _) (k1 l m a c)
    · rw [← hAf rfl, ← hBt rfl]
      refine le_trans ?_ ((con1 U V (Real.sqrt (G (fun i => tB (s' i)) (trc β)))
        (fun j k => Real.sqrt (G (fun i => tA (s' i)) (rt α j k)))).trans (le_of_eq (by ring)))
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      refine le_trans (le_of_eq (congrArg norm ?_)) ((IH a c (rt α a c) (trc β)).trans
        (le_of_eq (by ring)))
      refine Eq.trans ?_ (qf_bil _ _ _ _ _ _ _).symm
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
        congrArg (· * _) (k2 l m a c)
    · rw [← hAf rfl, ← hBf rfl]
      refine le_trans ?_ (con3 U V _ _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have : ∀ a, (∑ c : Fin 2, ∑ l : Q, ∑ m : Q,
          (∑ b, ((ch1 3 l m : ℝ) : ℂ) * p1 l a b * p1 m b c) *
          qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x))
          (fun x => α (Fin.cons l x)) (fun x => β (Fin.cons m x))) = ∑ j, ∑ k,
          qf s' (fun x => u (Fin.cons a x)) (fun x => v (Fin.cons a x)) (rt α j k) (rt β k j) := by
        intro a
        rw [Finset.sum_eq_single a]
        · have e : ∀ j k, qf s' (fun x => u (Fin.cons a x)) (fun x => v (Fin.cons a x)) (rt α j k)
              (rt β k j) = _ := fun j k => qf_bil _ _ _ _ _ _ _
          simp only [e]
          rw [swap22]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
          rw [k3, if_pos rfl, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
        · intro c _ hc
          refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
          rw [k3, if_neg hc.symm, zero_mul]
        · simp
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (congrArg norm (this a)).trans_le ?_
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => IH _ _ _ _)
    · rw [← hAf rfl, ← hBf rfl]
      refine le_trans ?_ (con4 U V _ _)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => IH a c (rt α a b) (rt β b c)))
      have e : ∀ b, qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x)) (rt α a b)
              (rt β b c) = _ := fun b => qf_bil _ _ _ _ _ _ _
      simp only [e, Fin.sum_univ_two (f := fun b => ∑ l : Q, _), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
        (congrArg (· * _) (k4 l m a c)).trans (by rw [Fin.sum_univ_two, add_mul])
    · rw [← hAf rfl, ← hBf rfl]
      refine le_trans ?_ ((con4 U V (fun j k => Real.sqrt (G (fun i => tB (s' i)) (rt β j k)))
        (fun j k => Real.sqrt (G (fun i => tA (s' i)) (rt α j k)))).trans (le_of_eq (by ring)))
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [Finset.mul_sum]
      refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => (IH a c (rt α b c) (rt β a b)).trans (le_of_eq (by ring))))
      have e : ∀ b, qf s' (fun x => u (Fin.cons c x)) (fun x => v (Fin.cons a x)) (rt α b c)
              (rt β a b) = _ := fun b => qf_bil _ _ _ _ _ _ _
      simp only [e, Fin.sum_univ_two (f := fun b => ∑ l : Q, _), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
        (congrArg (· * _) (k5 l m a c)).trans (by rw [Fin.sum_univ_two, add_mul])
end TL

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace TL
abbrev PV (n : ℕ) := Fin n → Q

noncomputable def pv {n : ℕ} (l : PV n) : Op n := Matrix.of fun a b => ∏ i, p1 (l i) (a i) (b i)

lemma pauli_pv {n : ℕ} (x : Bits n × Bits n) : (pauli x : Op n) = pv (fun i => (x.1 i, x.2 i)) := rfl

/-- phase of a product of one-qubit Paulis -/
noncomputable def ph (l m : Q) : ℂ :=
  Complex.I ^ (l.1.val * l.2.val + m.1.val * m.2.val) * (-1) ^ (l.2.val * m.1.val) *
    (Complex.I ^ ((l.1 + m.1).val * (l.2 + m.2).val))⁻¹

lemma p1_mul (l m : Q) (a b : Fin 2) : ∑ c, p1 l a c * p1 m c b = ph l m * p1 (l + m) a b := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases a <;> fin_cases b <;>
    simp [p1, ph, Fin.sum_univ_two]

lemma ph_comm (l m : Q) : ph l m = (sg1 l m : ℂ) * ph m l := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> simp [ph, sg1]

lemma ph_ne (l m : Q) : ph l m ≠ 0 := by simp [ph, Complex.I_ne_zero]
lemma ph_self (l : Q) : ph l l = 1 := by
  obtain ⟨l1, l2⟩ := l
  fin_cases l1 <;> fin_cases l2 <;> simp [ph]

def sg {n : ℕ} (l m : PV n) : ℝ := ∏ i, sg1 (l i) (m i)

lemma q2 (l : Q) : l + l = 0 := by
  obtain ⟨l1, l2⟩ := l
  fin_cases l1 <;> fin_cases l2 <;> rfl
lemma v2 {n : ℕ} (l : PV n) : l + l = 0 := funext fun i => q2 (l i)

lemma pv_mul {n : ℕ} (l m : PV n) : pv l * pv m = (∏ i, ph (l i) (m i)) • pv (l + m) := by
  ext a b
  simp only [Matrix.mul_apply, pv, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib, Pi.add_apply]
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun i c => p1 (l i) (a i) c * p1 (m i) c (b i))).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ => p1_mul _ _ _ _

lemma pv_zero {n : ℕ} : (pv 0 : Op n) = 1 := by
  ext a b
  simp only [pv, Matrix.of_apply, p1, Pi.zero_apply]
  by_cases h : a = b
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [hj]

lemma pv_sq {n : ℕ} (l : PV n) : pv l * pv l = (1 : Op n) := by
  rw [pv_mul, v2, pv_zero]; simp [ph_self]

lemma sg1_mul_self (l m : Q) : sg1 l m * sg1 l m = 1 := by
  rw [sg1, ← pow_add, ← two_mul, pow_mul]; norm_num
lemma sg_sq {n : ℕ} (l m : PV n) : sg l m * sg l m = 1 := by
  rw [sg, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => sg1_mul_self _ _
lemma sg_cases {n : ℕ} (l m : PV n) : sg l m = 1 ∨ sg l m = -1 := mul_self_eq_one_iff.mp (sg_sq l m)

lemma sg1_comm (l m : Q) : sg1 l m = sg1 m l := by
  rw [sg1, sg1, mul_comm l.1.val, mul_comm l.2.val, add_comm]
lemma sg_comm {n : ℕ} (l m : PV n) : sg l m = sg m l := Finset.prod_congr rfl fun i _ => sg1_comm _ _

lemma sg1_add (l l' m : Q) : sg1 (l + l') m = sg1 l m * sg1 l' m := by
  obtain ⟨l1, l2⟩ := l; obtain ⟨m1, m2⟩ := m; obtain ⟨n1, n2⟩ := l'
  fin_cases l1 <;> fin_cases l2 <;> fin_cases m1 <;> fin_cases m2 <;> fin_cases n1 <;> fin_cases n2 <;>
    simp [sg1]
lemma sg_add {n : ℕ} (l l' m : PV n) : sg (l + l') m = sg l m * sg l' m := by
  rw [sg, sg, sg, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => sg1_add _ _ _
lemma sg_self {n : ℕ} (l : PV n) : sg l l = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  rw [sg1, mul_comm (l i).2.val, ← two_mul, pow_mul]; norm_num
lemma sg_zero {n : ℕ} (m : PV n) : sg 0 m = 1 := Finset.prod_eq_one fun i _ => by simp [sg1]

lemma pv_comm {n : ℕ} (l m : PV n) : pv l * pv m = (sg l m : ℂ) • (pv m * pv l) := by
  rw [pv_mul, pv_mul, add_comm m l, smul_smul, sg]
  congr 1
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ph_comm _ _

lemma pv_star {n : ℕ} (l : PV n) : star (pv l) = pv l := by
  ext a b
  simp only [Matrix.star_apply, pv, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize l i = q; generalize a i = x; generalize b i = y
  obtain ⟨l1, l2⟩ := q
  fin_cases l1 <;> fin_cases l2 <;> fin_cases x <;> fin_cases y <;> simp [p1]

lemma pv_trace {n : ℕ} (l : PV n) : (pv l).trace = if l = 0 then (2 : ℂ) ^ n else 0 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun i c => p1 (l i) c c)).symm
  rw [Fintype.piFinset_univ] at h
  have e : (pv l).trace = ∑ x : Fin n → Fin 2, ∏ i, p1 (l i) (x i) (x i) := rfl
  rw [e, h]
  have h1 : ∀ q : Q, ∑ c, p1 q c c = if q = 0 then 2 else 0 := by
    rintro ⟨l1, l2⟩
    fin_cases l1 <;> fin_cases l2 <;> simp [p1, Fin.sum_univ_two, Prod.ext_iff] <;> norm_num
  simp only [h1]
  by_cases hl : l = 0
  · subst hl; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
    rw [if_neg hl, Finset.prod_eq_zero (Finset.mem_univ j)]
    exact if_neg hj

lemma add_eq_zero_iff' {n : ℕ} (l m : PV n) : l + m = 0 ↔ l = m := by
  constructor
  · intro h
    have : l + m + m = m := by rw [h, zero_add]
    rwa [add_assoc, v2, add_zero] at this
  · rintro rfl; exact v2 l

lemma pv_ne {n : ℕ} (l : PV n) : pv l ≠ 0 := by
  intro h
  have := pv_sq l
  rw [h, mul_zero] at this
  exact zero_ne_one this

lemma pv_inj {n : ℕ} {l m : PV n} {c : ℂ} (h : pv l = c • pv m) : l = m := by
  by_contra hlm
  have h1 : (pv l * pv m).trace = 0 := by
    rw [pv_mul, Matrix.trace_smul, pv_trace, if_neg (by rwa [add_eq_zero_iff']), smul_zero]
  rw [h, Matrix.smul_mul, pv_sq, Matrix.trace_smul, Matrix.trace_one] at h1
  have : c = 0 := by simpa using h1
  exact pv_ne l (by rw [h, this, zero_smul])

/-- `f` is the action of `U` on Pauli labels -/
def Acts {n : ℕ} (U : Matrix.unitaryGroup (Bits n) ℂ) (f : PV n → PV n) : Prop :=
  ∀ l, ∃ e : ℂ, e * e = 1 ∧ (U : Op n) * pv l * star (U : Op n) = e • pv (f l)

section acts
variable {n : ℕ} {U V : Matrix.unitaryGroup (Bits n) ℂ} {f g : PV n → PV n}

lemma uu (U : Matrix.unitaryGroup (Bits n) ℂ) : star (U : Op n) * (U : Op n) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2
lemma uu' (U : Matrix.unitaryGroup (Bits n) ℂ) : (U : Op n) * star (U : Op n) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

lemma e_ne {e : ℂ} (h : e * e = 1) : e ≠ 0 := by rintro rfl; simp at h

lemma Acts.uniq (h : Acts U f) (h' : ∀ X, (U : Op n) * X * star (U : Op n) =
    (V : Op n) * X * star (V : Op n)) (hg : Acts V g) : f = g := by
  funext l
  obtain ⟨e, he, h1⟩ := h l
  obtain ⟨e', he', h2⟩ := hg l
  rw [h', h2] at h1
  apply pv_inj (c := e * e')
  rw [mul_smul, h1, smul_smul, he, one_smul]

lemma Acts.mul (h : Acts U f) (hg : Acts V g) : Acts (U * V) (f ∘ g) := by
  intro l
  obtain ⟨e', he', h2⟩ := hg l
  obtain ⟨e, he, h1⟩ := h (g l)
  refine ⟨e' * e, by linear_combination e * e * he' + he, ?_⟩
  rw [mul_smul, Function.comp_apply, ← h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h2]
  have e : ((U * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) = (U : Op n) * (V : Op n) := rfl
  rw [e]
  simp only [star_mul, mul_assoc]

lemma conj_mul (U : Matrix.unitaryGroup (Bits n) ℂ) (X Y : Op n) :
    (U : Op n) * (X * Y) * star (U : Op n) =
      ((U : Op n) * X * star (U : Op n)) * ((U : Op n) * Y * star (U : Op n)) := by
  calc _ = (U : Op n) * X * 1 * Y * star (U : Op n) := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← uu U]; simp only [mul_assoc]

lemma Acts.add (h : Acts U f) (l m : PV n) : f (l + m) = f l + f m := by
  obtain ⟨e, he, h1⟩ := h l
  obtain ⟨e', he', h2⟩ := h m
  obtain ⟨e'', he'', h3⟩ := h (l + m)
  have h4 := conj_mul U (pv l) (pv m)
  rw [h1, h2, pv_mul, Matrix.mul_smul, Matrix.smul_mul, h3, Matrix.smul_mul, Matrix.mul_smul,
    pv_mul, smul_smul, smul_smul, smul_smul] at h4
  have hc : (∏ i, ph (l i) (m i)) * e'' ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ph_ne _ _) (e_ne he'')
  apply pv_inj (c := ((∏ i, ph (l i) (m i)) * e'')⁻¹ * (e * e' * ∏ i, ph (f l i) (f m i)))
  rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma Acts.sg (h : Acts U f) (l m : PV n) : sg (f l) (f m) = sg l m := by
  obtain ⟨e, he, h1⟩ := h l
  obtain ⟨e', he', h2⟩ := h m
  have h4 := conj_mul U (pv l) (pv m)
  have h5 := conj_mul U (pv m) (pv l)
  rw [pv_comm, Matrix.mul_smul, Matrix.smul_mul, h5, h1, h2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, pv_comm (f l)] at h4
  simp only [smul_smul] at h4
  have hne : pv (f m) * pv (f l) ≠ 0 := by
    rw [pv_mul]
    exact smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ph_ne _ _) (pv_ne _)
  have h6 := smul_left_injective ℂ hne h4
  have h7 : (TL.sg (f l) (f m) : ℂ) = TL.sg l m := by
    have hee : e * e' ≠ 0 := mul_ne_zero (e_ne he) (e_ne he')
    apply mul_left_cancel₀ hee
    linear_combination -h6
  exact_mod_cast h7

lemma Acts.inj (h : Acts U f) : Function.Injective f := by
  intro l m hlm
  obtain ⟨e, he, h1⟩ := h l
  obtain ⟨e', he', h2⟩ := h m
  have h3 : (U : Op n) * pv l * star (U : Op n) = (U : Op n) * ((e * e') • pv m) * star (U : Op n) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, h2, h1, hlm, smul_smul]
    congr 1; linear_combination (-e) * he'
  have h4 : ∀ X : Op n, star (U : Op n) * ((U : Op n) * X * star (U : Op n)) * (U : Op n) = X := by
    intro X
    calc _ = (star (U : Op n) * (U : Op n)) * X * (star (U : Op n) * (U : Op n)) := by
          simp only [mul_assoc]
      _ = _ := by rw [uu, one_mul, mul_one]
  exact pv_inj (by rw [← h4 (pv l), h3, h4])

lemma acts_of_clifford (h : IsClifford U) : ∃ f, Acts U f := by
  choose mu hmu using h
  refine ⟨fun l => (fun i => ((mu (fun i => (l i).1, fun i => (l i).2)).1 i,
    (mu (fun i => (l i).1, fun i => (l i).2)).2 i)), fun l => ?_⟩
  rcases hmu (fun i => (l i).1, fun i => (l i).2) with h | h
  · exact ⟨1, by norm_num, by rw [one_smul]; exact h⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact h⟩

lemma clifford_of_acts (h : Acts U f) : IsClifford U := by
  intro lam
  refine ⟨(fun i => (f (fun i => (lam.1 i, lam.2 i)) i).1, fun i => (f (fun i => (lam.1 i, lam.2 i)) i).2), ?_⟩
  obtain ⟨e, he, h1⟩ := h (fun i => (lam.1 i, lam.2 i))
  rcases mul_self_eq_one_iff.mp he with rfl | rfl
  · left; rw [one_smul] at h1; exact h1
  · right; rw [neg_one_smul] at h1; exact h1
end acts

/-- symplectic transvection -/
noncomputable def tv {n : ℕ} (u l : PV n) : PV n := if sg u l = 1 then l else u + l

lemma tv_acts {n : ℕ} (u : PV n) : ∃ U : Matrix.unitaryGroup (Bits n) ℂ, Acts U (tv u) := by
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hr
  have hrr : r * r = 1 / 2 := by
    rw [hr, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
  have hrs : star r = r := by rw [hr]; exact Complex.conj_ofReal _
  set W : Op n := r • (1 + Complex.I • pv u) with hW
  have hWs : star W = r • (1 - Complex.I • pv u) := by
    rw [hW, star_smul, star_add, star_smul, pv_star, hrs, star_one]
    congr 1
    rw [sub_eq_add_neg, ← neg_smul]; congr 2; exact Complex.conj_I
  have hWX : ∀ X : Op n, W * X * star W = (1 / 2 : ℂ) •
      (X - Complex.I • (X * pv u) + Complex.I • (pv u * X) + pv u * X * pv u) := by
    intro X
    rw [hWs, hW, ← hrr]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, one_mul, mul_one,
      smul_sub, smul_add]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (-(r * r) * (pv u * X * pv u) a b) * hI
  have hu : W ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have := hWX 1
    rw [mul_one] at this
    rw [this, one_mul, mul_one, pv_sq, sub_add_cancel, ← two_smul ℂ (1 : Op n), smul_smul]
    norm_num
  refine ⟨⟨W, hu⟩, fun l => ?_⟩
  change ∃ e : ℂ, e * e = 1 ∧ W * pv l * star W = e • pv (tv u l)
  rcases sg_cases u l with h | h
  · refine ⟨1, by norm_num, ?_⟩
    have hc : pv u * pv l = pv l * pv u := by rw [pv_comm, h]; simp
    rw [hWX, tv, if_pos h, hc, sub_add_cancel, mul_assoc, pv_sq, mul_one, ← two_smul ℂ (pv l),
      smul_smul]
    norm_num
  · have hc : pv l * pv u = -(pv u * pv l) := by rw [pv_comm u l, h]; simp
    have e1 : W * pv l * star W = Complex.I • (pv u * pv l) := by
      rw [hWX, mul_assoc, hc, mul_neg, ← mul_assoc, pv_sq, one_mul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
      ring
    have e2 : (Complex.I • (pv u * pv l)) * (Complex.I • (pv u * pv l)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      calc _ = (-1 : ℂ) • (pv u * (pv l * pv u) * pv l) := by simp only [mul_assoc]
        _ = _ := by
          rw [hc, mul_neg, ← mul_assoc, pv_sq, one_mul, neg_mul, pv_sq]; simp
    rw [e1, tv, if_neg (by rw [h]; norm_num), pv_mul, smul_smul]
    refine ⟨_, ?_, rfl⟩
    rw [pv_mul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, pv_sq, smul_smul] at e2
    have := congrArg Matrix.trace e2
    rw [Matrix.trace_smul, smul_eq_mul] at this
    refine mul_right_cancel₀ (b := (1 : Op n).trace) ?_ (this.trans (one_mul _).symm)
    simp
end TL

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace TL
section lab
variable {n : ℕ}

lemma rep_acts (c : CliffordLabel n) : ∃ f, Acts c.rep f := acts_of_clifford c.rep_isClifford
/-- the Pauli action of a Clifford label -/
noncomputable def aL (c : CliffordLabel n) : PV n → PV n := (rep_acts c).choose
lemma aL_spec (c : CliffordLabel n) : Acts c.rep (aL c) := (rep_acts c).choose_spec

lemma rep_mk (U : Matrix.unitaryGroup (Bits n) ℂ) (hU : IsClifford U) (X : Op n) :
    ((CliffordLabel.rep (Quotient.mk (cliffordPhaseSetoid n) ⟨U, hU⟩) : _) : Op n) * X *
      star ((CliffordLabel.rep (Quotient.mk (cliffordPhaseSetoid n) ⟨U, hU⟩) : _) : Op n) =
      (U : Op n) * X * star (U : Op n) :=
  Quotient.mk_out (s := cliffordPhaseSetoid n) (⟨U, hU⟩ : {U // IsClifford U}) X

lemma aL_mk (U : Matrix.unitaryGroup (Bits n) ℂ) (hU : IsClifford U) {f : PV n → PV n}
    (hf : Acts U f) : aL (Quotient.mk (cliffordPhaseSetoid n) ⟨U, hU⟩) = f :=
  (aL_spec _).uniq (rep_mk U hU) hf

/-- right translation of labels -/
noncomputable def rtr (V : Matrix.unitaryGroup (Bits n) ℂ) {g : PV n → PV n} (hV : Acts V g)
    (c : CliffordLabel n) : CliffordLabel n :=
  Quotient.mk (cliffordPhaseSetoid n) ⟨c.rep * V, clifford_of_acts ((aL_spec c).mul hV)⟩

lemma aL_rtr (V : Matrix.unitaryGroup (Bits n) ℂ) {g : PV n → PV n} (hV : Acts V g)
    (c : CliffordLabel n) : aL (rtr V hV c) = aL c ∘ g := aL_mk _ _ ((aL_spec c).mul hV)

lemma rtr_inj (V : Matrix.unitaryGroup (Bits n) ℂ) {g : PV n → PV n} (hV : Acts V g) :
    Function.Injective (rtr V hV) := by
  intro c c' h
  have h1 : ∀ X : Op n, ((c.rep * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) * X *
      star ((c.rep * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) =
      ((c'.rep * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) * X *
      star ((c'.rep * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) := Quotient.exact h
  rw [← Quotient.out_eq c, ← Quotient.out_eq c']
  apply Quotient.sound
  intro X
  have h2 := h1 (star (V : Op n) * X * (V : Op n))
  have e : ∀ W : Matrix.unitaryGroup (Bits n) ℂ, ((W * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) *
      (star (V : Op n) * X * (V : Op n)) * star ((W * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) =
      (W : Op n) * X * star (W : Op n) := by
    intro W
    have e : ((W * V : Matrix.unitaryGroup (Bits n) ℂ) : Op n) = (W : Op n) * (V : Op n) := rfl
    rw [e, star_mul]
    calc _ = (W : Op n) * ((V : Op n) * star (V : Op n)) * X * ((V : Op n) * star (V : Op n)) *
          star (W : Op n) := by simp only [mul_assoc]
      _ = _ := by rw [uu', mul_one, mul_one]
  rw [e, e] at h2
  exact h2

variable [Fintype (CliffordLabel n)]

/-- the average over uniformly random Clifford labels -/
noncomputable def MF (F : PV n → PV n → ℝ) (p q : PV n) : ℝ :=
  (1 / (Fintype.card (CliffordLabel n) : ℝ)) * ∑ c, F (aL c p) (aL c q)

lemma MF_inv (F : PV n → PV n → ℝ) {V : Matrix.unitaryGroup (Bits n) ℂ} {g : PV n → PV n}
    (hV : Acts V g) (p q : PV n) : MF F (g p) (g q) = MF F p q := by
  unfold MF
  congr 1
  have hb : Function.Bijective (rtr V hV) := Finite.injective_iff_bijective.mp (rtr_inj V hV)
  have := (Equiv.ofBijective _ hb).sum_comp (fun c => F (aL c p) (aL c q))
  rw [← this]
  exact Finset.sum_congr rfl fun c _ => by
    rw [Equiv.ofBijective_apply, aL_rtr]; rfl
end lab

/-! character sums -/
section chars
variable {n : ℕ}
lemma sum_sg (x : PV n) : ∑ r, sg x r = if x = 0 then (4 : ℝ) ^ n else 0 := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Q))
    (fun i c => sg1 (x i) c)).symm
  rw [Fintype.piFinset_univ] at h
  have e : ∑ r, sg x r = ∑ r : Fin n → Q, ∏ i, sg1 (x i) (r i) := rfl
  rw [e, h]
  have h1 : ∀ q : Q, ∑ c, sg1 q c = if q = 0 then 4 else 0 := by
    rintro ⟨l1, l2⟩
    fin_cases l1 <;> fin_cases l2 <;>
      simp [sg1, Fin.sum_univ_two, Prod.ext_iff, Fintype.sum_prod_type] <;> norm_num
  simp only [h1]
  by_cases hl : x = 0
  · subst hl; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hl
    rw [if_neg hl, Finset.prod_eq_zero (Finset.mem_univ j)]
    exact if_neg hj

lemma sg_add' (l m m' : PV n) : sg l (m + m') = sg l m * sg l m' := by
  rw [sg_comm, sg_add, sg_comm m, sg_comm m']

lemma ex1 {p p' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) : ∃ r, sg p r = -1 ∧ sg p' r = -1 := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ r, (1 - sg p r) * (1 - sg p' r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases sg_cases p r with h | h
    · rw [h]; ring
    · rw [(sg_cases p' r).resolve_right (hcon r h)]; ring
  have h1 : ∑ r, (1 - sg p r) * (1 - sg p' r) =
      ∑ r : PV n, sg 0 r - ∑ r, sg p r - ∑ r, sg p' r + ∑ r, sg (p + p') r := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [sg_zero, sg_add]; ring
  rw [h1, sum_sg, sum_sg, sum_sg, sum_sg, if_neg hp, if_neg hp', if_pos rfl] at h0
  have : (0 : ℝ) < 4 ^ n := by positivity
  split_ifs at h0 <;> linarith

lemma ex2 {p q q' : PV n} (hp : p ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0) (h1 : p ≠ q) (h2 : p ≠ q')
    (h3 : q ≠ q') (hs : sg p q = sg p q') (hqq : sg q q' = 1) :
    ∃ r, sg p r = sg p q ∧ sg q r = -1 ∧ sg q' r = -1 := by
  by_contra hcon
  push Not at hcon
  set a := sg p q with ha
  have haa : a * a = 1 := sg_sq _ _
  have h0 : ∑ r, (1 + a * sg p r) * (1 - sg q r) * (1 - sg q' r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : sg p r = a
    · rcases sg_cases q r with h | h
      · rw [h]; ring
      · rw [(sg_cases q' r).resolve_right (hcon r hr h)]; ring
    · have : a * sg p r = -1 := by
        rcases sg_cases p r with h | h <;> rcases sg_cases p q with h' | h' <;>
          rw [← ha] at h' <;> rw [h, h'] at hr ⊢ <;> first | exact absurd rfl hr | norm_num
      rw [this]; ring
  have h1 : ∑ r, (1 + a * sg p r) * (1 - sg q r) * (1 - sg q' r) =
      ∑ r : PV n, sg 0 r + a * ∑ r, sg p r - ∑ r, sg q r - ∑ r, sg q' r + ∑ r, sg (q + q') r
      - a * ∑ r, sg (p + q) r - a * ∑ r, sg (p + q') r + a * ∑ r, sg (p + q + q') r := by
    simp only [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [sg_zero, sg_add]; ring
  rw [h1] at h0
  simp only [sum_sg] at h0
  rw [if_pos trivial, if_neg hp, if_neg hq, if_neg hq', if_neg (by rwa [add_eq_zero_iff']),
    if_neg (by rwa [add_eq_zero_iff']), if_neg (by rwa [add_eq_zero_iff'])] at h0
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  split_ifs at h0 with h5
  · have h6 : p + q = q' := (add_eq_zero_iff' _ _).mp h5
    have h7 : a = 1 := by
      rw [ha, sg_comm, ← hqq, ← h6, sg_add', sg_self, mul_one]
    rw [h7] at h0; linarith
  · linarith
end chars

/-- symmetries of all averages -/
structure Sy {n : ℕ} (g : PV n → PV n) : Prop where
  ex : ∃ V : Matrix.unitaryGroup (Bits n) ℂ, Acts V g

section trans
variable {n : ℕ}

lemma Sy.comp {f g : PV n → PV n} (hf : Sy f) (hg : Sy g) : Sy (f ∘ g) := by
  obtain ⟨U, hU⟩ := hf; obtain ⟨V, hV⟩ := hg
  exact ⟨U * V, hU.mul hV⟩
lemma sy_tv (u : PV n) : Sy (tv u) := ⟨tv_acts u⟩
lemma Acts.zero {U : Matrix.unitaryGroup (Bits n) ℂ} {f : PV n → PV n} (h : Acts U f) : f 0 = 0 := by
  have := h.add 0 0
  rw [add_zero] at this
  rw [this]; exact v2 _

lemma tv_move {p p' : PV n} (h : sg p p' = -1) : tv (p + p') p = p' := by
  rw [tv, sg_add, sg_self, sg_comm p' p, h, if_neg (by norm_num), add_comm p p', add_assoc, v2, add_zero]
lemma tv_fix {u p : PV n} (h : sg u p = 1) : tv u p = p := by rw [tv, if_pos h]

lemma mv1 {p p' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) : ∃ g, Sy g ∧ g p = p' := by
  obtain ⟨r, h1, h2⟩ := ex1 hp hp'
  refine ⟨tv (r + p') ∘ tv (p + r), (sy_tv _).comp (sy_tv _), ?_⟩
  rw [Function.comp_apply, tv_move h1, tv_move (by rw [sg_comm]; exact h2)]

lemma mv2 {p q q' : PV n} (hp : p ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0) (h1 : p ≠ q) (h2 : p ≠ q')
    (hs : sg p q = sg p q') : ∃ g, Sy g ∧ g p = p ∧ g q = q' := by
  have key : ∀ {x y : PV n}, sg p x = sg p y → sg x y = -1 → tv (x + y) p = p ∧ tv (x + y) x = y := by
    intro x y hxy h
    refine ⟨tv_fix ?_, tv_move h⟩
    rw [sg_comm, sg_add', hxy, sg_sq]
  by_cases h3 : q = q'
  · subst h3
    refine ⟨tv 0, sy_tv _, tv_fix (sg_zero _), tv_fix (sg_zero _)⟩
  rcases sg_cases q q' with h | h
  · obtain ⟨r, e1, e2, e3⟩ := ex2 hp hq hq' h1 h2 h3 hs h
    obtain ⟨a1, a2⟩ := key e1.symm e2
    obtain ⟨b1, b2⟩ := key (e1.trans hs) (by rw [sg_comm]; exact e3)
    exact ⟨tv (r + q') ∘ tv (q + r), (sy_tv _).comp (sy_tv _), by rw [Function.comp_apply, a1, b1],
      by rw [Function.comp_apply, a2, b2]⟩
  · obtain ⟨a1, a2⟩ := key hs h
    exact ⟨_, sy_tv _, a1, a2⟩

variable [Fintype (CliffordLabel n)] (F : PV n → PV n → ℝ)

lemma MF_sy {g : PV n → PV n} (h : Sy g) (p q : PV n) : MF F (g p) (g q) = MF F p q := by
  obtain ⟨V, hV⟩ := h; exact MF_inv F hV p q
omit [Fintype (CliffordLabel n)] in
lemma Sy.zero {g : PV n → PV n} (h : Sy g) : g 0 = 0 := by obtain ⟨V, hV⟩ := h; exact hV.zero

lemma MF_p0 {p p' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) : MF F p 0 = MF F p' 0 := by
  obtain ⟨g, hg, h⟩ := mv1 hp hp'
  rw [← MF_sy F hg p 0, h, hg.zero]
lemma MF_0q {p p' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) : MF F 0 p = MF F 0 p' := by
  obtain ⟨g, hg, h⟩ := mv1 hp hp'
  rw [← MF_sy F hg 0 p, h, hg.zero]
lemma MF_pp {p p' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) : MF F p p = MF F p' p' := by
  obtain ⟨g, hg, h⟩ := mv1 hp hp'
  rw [← MF_sy F hg p p, h]
lemma MF_pq {p q p' q' : PV n} (hp : p ≠ 0) (hp' : p' ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : p ≠ q) (h' : p' ≠ q') (hs : sg p q = sg p' q') : MF F p q = MF F p' q' := by
  obtain ⟨g, hg, e⟩ := mv1 hp hp'
  obtain ⟨V, hV⟩ := hg.ex
  have h1 : g q ≠ 0 := by rw [← hg.zero]; exact fun h => hq (hV.inj h)
  have h2 : p' ≠ g q := by rw [← e]; exact fun hh => h (hV.inj hh)
  have h3 : sg p' (g q) = sg p' q' := by rw [← hs, ← hV.sg p q, e]
  obtain ⟨g2, hg2, e1, e2⟩ := mv2 hp' h1 hq' h2 h' h3
  rw [← MF_sy F hg p q, e, ← MF_sy F hg2 p' (g q), e1, e2]

/-- the value on a type, computed by averaging over the type -/
lemma TV (χ : PV n → PV n → ℝ) (hχ : ∀ {U : Matrix.unitaryGroup (Bits n) ℂ} {f : PV n → PV n},
    Acts U f → ∀ p q, χ (f p) (f q) = χ p q) (v : ℝ) (hv : ∀ p q, χ p q ≠ 0 → MF F p q = v) :
    v * ∑ p, ∑ q, χ p q = ∑ p, ∑ q, χ p q * F p q := by
  have h1 : ∑ p, ∑ q, χ p q * MF F p q = v * ∑ p, ∑ q, χ p q := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : χ p q = 0
    · rw [h]; ring
    · rw [hv p q h]; ring
  rw [← h1]
  have h2 : ∀ c : CliffordLabel n, ∑ p, ∑ q, χ p q * F (aL c p) (aL c q) = ∑ p, ∑ q, χ p q * F p q := by
    intro c
    have hb : Function.Bijective (aL c) := Finite.injective_iff_bijective.mp (aL_spec c).inj
    rw [← (Equiv.ofBijective _ hb).sum_comp (fun p => ∑ q, χ p q * F p q)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← (Equiv.ofBijective _ hb).sum_comp (fun q => χ _ q * F _ q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.ofBijective_apply]
    rw [hχ (aL_spec c)]
  have hN : (Fintype.card (CliffordLabel n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc _ = (1 / (Fintype.card (CliffordLabel n) : ℝ)) * ∑ c : CliffordLabel n,
        ∑ p, ∑ q, χ p q * F (aL c p) (aL c q) := by
        simp only [MF, Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (CliffordLabel n)))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset (CliffordLabel n)))]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = _ := by
        simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
end trans
end TL

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace TL

lemma pv_card (n : ℕ) : (Fintype.card (PV n) : ℝ) = 4 ^ n := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; norm_num

section val
variable {n : ℕ} [Fintype (CliffordLabel n)] (F : PV n → PV n → ℝ)

lemma val00 : MF F 0 0 = F 0 0 := by
  have hN : (Fintype.card (CliffordLabel n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ c : CliffordLabel n, F (aL c 0) (aL c 0) = F 0 0 := fun c => by rw [(aL_spec c).zero]
  simp only [MF, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [Fintype (CliffordLabel n)] in
lemma ae0 {U : Matrix.unitaryGroup (Bits n) ℂ} {f : PV n → PV n} (h : Acts U f) (p : PV n) :
    f p = 0 ↔ p = 0 := ⟨fun e => h.inj (e.trans h.zero.symm), fun e => by rw [e, h.zero]⟩

lemma valp0 {p : PV n} (hp : p ≠ 0) : MF F p 0 * (4 ^ n - 1) = ∑ x, F x 0 - F 0 0 := by
  have := TV F (fun p q => if p ≠ 0 ∧ q = 0 then 1 else 0)
    (fun h p q => by simp only [ne_eq, ae0 h]) (MF F p 0) (by
      intro p' q h
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      obtain ⟨h1, rfl⟩ := h
      exact MF_p0 F h1 hp)
  have e : ∀ G : PV n → PV n → ℝ, ∑ p, ∑ q, (if p ≠ 0 ∧ q = 0 then (1 : ℝ) else 0) * G p q =
      ∑ x, G x 0 - G 0 0 := by
    intro G
    have : ∀ p, ∑ q, (if p ≠ 0 ∧ q = 0 then (1 : ℝ) else 0) * G p q = G p 0 - if p = 0 then G p 0 else 0 := by
      intro p
      rw [Finset.sum_eq_single 0]
      · by_cases h : p = 0 <;> simp [h]
      · intro q _ hq; simp [hq]
      · simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e F] at this
  have e1 := e (fun _ _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pv_card] at e1
  rw [e1] at this
  exact this

lemma val0q {p : PV n} (hp : p ≠ 0) : MF F 0 p * (4 ^ n - 1) = ∑ x, F 0 x - F 0 0 := by
  have := valp0 (fun p q => F q p) hp
  exact this

lemma valpp {p : PV n} (hp : p ≠ 0) : MF F p p * (4 ^ n - 1) = ∑ x, F x x - F 0 0 := by
  have := valp0 (fun p _ => F p p) hp
  exact this

/-- weight of the nondegenerate commuting (`a = 1`) or anticommuting (`a = -1`) pairs -/
noncomputable def cw (a : ℝ) (p q : PV n) : ℝ :=
  (1 + a * sg p q) / 2 * (1 - (if p = 0 then 1 else 0) - (if q = 0 then 1 else 0) -
    (if p = q then 1 else 0) + 2 * (if p = 0 then (if q = 0 then 1 else 0) else 0))

omit [Fintype (CliffordLabel n)] in
lemma sg_zero' (p : PV n) : sg p 0 = 1 := by rw [sg_comm, sg_zero]

omit [Fintype (CliffordLabel n)] in
lemma cw_ne {a : ℝ} {p q : PV n} (h : cw a p q ≠ 0) :
    p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ a * sg p q ≠ -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h1 <;> apply h <;> unfold cw
  · subst h1; by_cases h2 : q = 0
    · subst h2; simp; right; norm_num
    · simp [h2, Ne.symm h2]
  · subst h1; by_cases h2 : p = 0
    · subst h2; simp; right; norm_num
    · simp [h2]
  · subst h1; by_cases h2 : p = 0
    · subst h2; simp; right; norm_num
    · simp [h2]
  · rw [h1]; ring

omit [Fintype (CliffordLabel n)] in
lemma cw_inv (a : ℝ) {U : Matrix.unitaryGroup (Bits n) ℂ} {f : PV n → PV n} (h : Acts U f)
    (p q : PV n) : cw a (f p) (f q) = cw a p q := by
  have e : f p = f q ↔ p = q := h.inj.eq_iff
  simp only [cw, ae0 h, h.sg, e]

omit [Fintype (CliffordLabel n)] in
lemma cw_sum (a : ℝ) (G : PV n → PV n → ℝ) : ∑ p, ∑ q, cw a p q * G p q =
    (∑ p, ∑ q, G p q + a * ∑ p, ∑ q, sg p q * G p q) / 2 -
      (1 + a) / 2 * (∑ x, G x 0 + ∑ x, G 0 x + ∑ x, G x x - 2 * G 0 0) := by
  have h1 : ∀ p q, cw a p q * G p q = (1 / 2 * G p q + a / 2 * (sg p q * G p q)) -
      (1 + a) / 2 * (if p = 0 then G p q else 0) - (1 + a) / 2 * (if q = 0 then G p q else 0) -
      (1 + a) / 2 * (if p = q then G p q else 0) +
      (1 + a) * (if p = 0 then (if q = 0 then G p q else 0) else 0) := by
    intro p q
    unfold cw
    by_cases hp : p = 0
    · subst hp
      by_cases hq : q = 0
      · subst hq; simp [sg_zero]; ring
      · simp [sg_zero, hq, Ne.symm hq]; ring
    · by_cases hq : q = 0
      · subst hq; simp [sg_zero', hp]; ring
      · by_cases hpq : p = q
        · subst hpq; simp [sg_self, hp]; ring
        · simp [hp, hq, hpq]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ p : PV n, ∑ q : PV n, (if p = 0 then G p q else 0) = ∑ x, G 0 x := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  have e2 : ∑ p : PV n, ∑ q : PV n, (if q = 0 then G p q else 0) = ∑ x, G x 0 := by simp
  have e3 : ∑ p : PV n, ∑ q : PV n, (if p = q then G p q else 0) = ∑ x, G x x := by simp
  have e4 : ∑ p : PV n, ∑ q : PV n, (if p = 0 then (if q = 0 then G p q else 0) else 0) = G 0 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  rw [e1, e2, e3, e4]; ring

omit [Fintype (CliffordLabel n)] in
lemma sum_sgn : ∑ p : PV n, ∑ q : PV n, sg p q = 4 ^ n := by simp only [sum_sg]; simp

lemma valcw (a : ℝ) {p q : PV n} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hs : a * sg p q ≠ -1)
    (ha : a * a = 1) :
    MF F p q * (((4 ^ n) ^ 2 + a * 4 ^ n) / 2 - (1 + a) / 2 * (3 * 4 ^ n - 2)) =
    (∑ p, ∑ q, F p q + a * ∑ p, ∑ q, sg p q * F p q) / 2 -
      (1 + a) / 2 * (∑ x, F x 0 + ∑ x, F 0 x + ∑ x, F x x - 2 * F 0 0) := by
  have h2 : ∀ {x y : PV n}, a * sg x y ≠ -1 → sg x y = a := by
    intro x y h
    rcases mul_self_eq_one_iff.mp ha with h1 | h1 <;> rcases sg_cases x y with h3 | h3 <;>
      rw [h1, h3] at h ⊢ <;> norm_num at h
  have := TV F (cw a) (fun h p q => cw_inv a h p q) (MF F p q) (by
      intro p' q' h
      obtain ⟨h3, h4, h5, h6⟩ := cw_ne h
      exact MF_pq F h3 hp h4 hq h5 hpq ((h2 h6).trans (h2 hs).symm))
  rw [cw_sum] at this
  have e1 := cw_sum (n := n) a (fun _ _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pv_card, sum_sgn] at e1
  rw [e1] at this
  rw [← this]; ring
end val
end TL

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace TL

lemma prodsum {n : ℕ} (f : Fin n → Q → ℝ) : ∑ x : PV n, ∏ i, f i (x i) = ∏ i, ∑ l, f i l := by
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Q)) f).symm
  rwa [Fintype.piFinset_univ] at h

lemma prodsum2 {n : ℕ} (K : Fin n → Q → Q → ℝ) :
    ∑ p : PV n, ∑ q : PV n, ∏ i, K i (p i) (q i) = ∏ i, ∑ l, ∑ m, K i l m := by
  rw [← prodsum]
  exact Finset.sum_congr rfl fun p _ => prodsum (fun i => K i (p i))

lemma prodsum3 {n : ℕ} (K : Fin n → Q → Q → ℝ) :
    ∑ p : PV n, ∑ q : PV n, sg p q * ∏ i, K i (p i) (q i) = ∏ i, ∑ l, ∑ m, sg1 l m * K i l m := by
  rw [← prodsum2]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [sg, ← Finset.prod_mul_distrib]

/-- the six pairing characters -/
noncomputable def chi {n : ℕ} (s : Fin 6) (p q : PV n) : ℝ := ∏ i, ch1 s (p i) (q i)

section closed
variable {n : ℕ} (p q : PV n)
lemma all0 (p : PV n) : (∀ i ∈ Finset.univ, p i = 0) ↔ p = 0 :=
  ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => by rw [h]; rfl⟩

lemma chi0 : chi 0 p q = if p = 0 ∧ q = 0 then ((2 : ℝ) ^ n) ^ 2 else 0 := by
  simp only [chi, ch1, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : (∀ i ∈ Finset.univ, p i = 0 ∧ q i = 0) ↔ (p = 0 ∧ q = 0) := by
    rw [← all0 p, ← all0 q]; exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [this]
  rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
lemma chi1 : chi 1 p q = if p = 0 then (2 : ℝ) ^ n else 0 := by
  simp only [chi, ch1, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, all0]
lemma chi2 : chi 2 p q = if q = 0 then (2 : ℝ) ^ n else 0 := by
  simp only [chi, ch1, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, all0]
lemma chi3 : chi 3 p q = if p = q then (2 : ℝ) ^ n else 0 := by
  have : (∀ i ∈ Finset.univ, p i = q i) ↔ p = q :=
    ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => by rw [h]⟩
  simp only [chi, ch1, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, this]
lemma chi4 : chi 4 p q = 1 := by simp [chi, ch1]
lemma chi5 : chi 5 p q = sg p q := rfl

lemma chi_inv (s : Fin 6) {U : Matrix.unitaryGroup (Bits n) ℂ} {f : PV n → PV n} (h : Acts U f) :
    chi s (f p) (f q) = chi s p q := by
  have e : f p = f q ↔ p = q := h.inj.eq_iff
  fin_cases s
  · refine (chi0 _ _).trans (Eq.trans ?_ (chi0 p q).symm); simp only [ae0 h]
  · refine (chi1 _ _).trans (Eq.trans ?_ (chi1 p q).symm); simp only [ae0 h]
  · refine (chi2 _ _).trans (Eq.trans ?_ (chi2 p q).symm); simp only [ae0 h]
  · refine (chi3 _ _).trans (Eq.trans ?_ (chi3 p q).symm); simp only [e]
  · exact (chi4 _ _).trans (chi4 _ _).symm
  · exact h.sg p q

/-- coefficients of an invariant function in the six characters -/
noncomputable def tt (D v00 vp0 v0q vpp vc va : ℝ) (s : Fin 6) : ℝ :=
  match s with
  | 0 => (v00 - vp0 - v0q - vpp + 2 * vc) / D ^ 2
  | 1 => (v0q - vc) / D
  | 2 => (vp0 - vc) / D
  | 3 => (vpp - vc) / D
  | 4 => (vc + va) / 2
  | 5 => (vc - va) / 2

lemma decomp (G : PV n → PV n → ℝ) {v00 vp0 v0q vpp vc va : ℝ} (h0 : G 0 0 = v00)
    (hp0 : ∀ p, p ≠ 0 → G p 0 = vp0) (h0q : ∀ q, q ≠ 0 → G 0 q = v0q)
    (hpp : ∀ p, p ≠ 0 → G p p = vpp)
    (hc : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → sg p q = 1 → G p q = vc)
    (ha : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → sg p q = -1 → G p q = va) (p q : PV n) :
    G p q = ∑ s, tt (2 ^ n) v00 vp0 v0q vpp vc va s * chi s p q := by
  have hD : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [Fin.sum_univ_six, chi0, chi1, chi2, chi3, chi4, chi5, tt]
  by_cases hp : p = 0
  · subst hp
    by_cases hq : q = 0
    · subst hq
      simp only [sg_zero, and_self, if_true, h0]
      field_simp; ring
    · rw [h0q q hq]
      simp only [hq, Ne.symm hq, sg_zero, and_false, if_true, if_false]
      field_simp; ring
  · by_cases hq : q = 0
    · subst hq
      rw [hp0 p hp]
      simp only [hp, sg_zero', false_and, if_true, if_false]
      field_simp; ring
    · by_cases hpq : p = q
      · subst hpq
        rw [hpp p hp]
        simp only [hp, sg_self, false_and, if_true, if_false]
        field_simp; ring
      · simp only [hp, hq, hpq, false_and, if_false, mul_zero, zero_add]
        rcases sg_cases p q with h | h
        · rw [hc p q hp hq hpq h, h]; ring
        · rw [ha p q hp hq hpq h, h]; ring
end closed

/-- the diagonal-type indicator -/
noncomputable def zt {n : ℕ} (p : PV n) : ℝ := ∏ i, if (p i).1 = 0 then 1 else 0

/-- second-layer average -/
lemma layer2 {n : ℕ} (hn : 2 ≤ n) [Fintype (CliffordLabel n)] (p q : PV n) :
    ((2 : ℝ) ^ n + 1) * (2 ^ n + 2) * MF (fun p q => zt p * zt q) p q = ∑ s, chi s p q := by
  set D : ℝ := 2 ^ n with hD
  have hD4 : 4 ≤ D := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have hN : (4 : ℝ) ^ n = D ^ 2 := by rw [hD, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  set F : PV n → PV n → ℝ := fun p q => zt p * zt q with hF
  have hz0 : zt (0 : PV n) = 1 := by simp [zt]
  have hzs : ∑ x : PV n, zt x = D := by
    simp only [zt]
    rw [prodsum (fun _ l => if l.1 = 0 then 1 else 0)]
    have h1 : ∑ l : Q, (if l.1 = 0 then (1 : ℝ) else 0) = 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hzz : ∀ x : PV n, zt x * zt x = zt x := by
    intro x; simp only [zt, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> norm_num
  have e0 : F 0 0 = 1 := by simp only [hF, hz0, mul_one]
  have ep : ∑ x, F x 0 = D := by simp only [hF, hz0, mul_one, hzs]
  have eq : ∑ x, F 0 x = D := by simp only [hF, hz0, one_mul, hzs]
  have ed : ∑ x, F x x = D := by simp only [hF, hzz, hzs]
  have eS : ∑ p, ∑ q, F p q = D ^ 2 := by
    simp only [hF, ← Finset.mul_sum, hzs, ← Finset.sum_mul]; ring
  have eT : ∑ p, ∑ q, sg p q * F p q = D ^ 2 := by
    have : ∀ p q : PV n, F p q = ∏ i, ((if (p i).1 = 0 then 1 else 0) * (if (q i).1 = 0 then 1 else 0)) := by
      intro p q; rw [Finset.prod_mul_distrib]; rfl
    simp only [this]
    rw [prodsum3 (fun _ l m => (if l.1 = 0 then 1 else 0) * (if m.1 = 0 then 1 else 0))]
    rw [← hN]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, sg1]; norm_num
  have n1 : D ^ 2 - 1 ≠ 0 := by nlinarith
  have n2 : D ^ 2 - 4 ≠ 0 := by nlinarith
  have w0 : MF F 0 0 = 1 := by rw [val00, e0]
  have wp : ∀ p, p ≠ 0 → MF F p 0 = 1 / (D + 1) := by
    intro p hp; have := valp0 F hp; rw [hN, ep, e0] at this
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show D - 1 ≠ 0 by linarith); linear_combination this
  have wq : ∀ p, p ≠ 0 → MF F 0 p = 1 / (D + 1) := by
    intro p hp; have := val0q F hp; rw [hN, eq, e0] at this
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show D - 1 ≠ 0 by linarith); linear_combination this
  have wd : ∀ p, p ≠ 0 → MF F p p = 1 / (D + 1) := by
    intro p hp; have := valpp F hp; rw [hN, ed, e0] at this
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show D - 1 ≠ 0 by linarith); linear_combination this
  have wc : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → sg p q = 1 → MF F p q = 2 / ((D + 1) * (D + 2)) := by
    intro p q hp hq hpq hs
    have := valcw F 1 hp hq hpq (by rw [hs]; norm_num) (by norm_num)
    rw [hN, ep, eq, ed, e0, eS, eT] at this
    rw [eq_div_iff (by positivity)]
    apply mul_right_cancel₀ (show (D - 1) * (D - 2) ≠ 0 from mul_ne_zero (by linarith) (by linarith))
    linear_combination 2 * this
  have wa : ∀ p q, p ≠ 0 → q ≠ 0 → p ≠ q → sg p q = -1 → MF F p q = 0 := by
    intro p q hp hq hpq hs
    have := valcw F (-1) hp hq hpq (by rw [hs]; norm_num) (by norm_num)
    rw [hN, ep, eq, ed, e0, eS, eT] at this
    apply mul_right_cancel₀ (show D ^ 2 * (D ^ 2 - 1) ≠ 0 from mul_ne_zero (by positivity) n1)
    linear_combination 2 * this
  rw [decomp (MF F) w0 wp wq wd wc wa p q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc]
  convert one_mul _ using 2
  rw [← hD]
  have d1 : D + 1 ≠ 0 := by positivity
  have d2 : D + 2 ≠ 0 := by positivity
  have d3 : D ≠ 0 := by positivity
  fin_cases s <;> simp only [tt] <;> field_simp <;> ring
end TL

end

section

open ClassicalShadow.Linear ShallowShadows.ShadowNorm

namespace TL
def ec : Fin 6 → ℕ := ![2,1,1,1,0,0]
def ea : Fin 6 → ℕ := ![2,1,3,1,2,2]
def eb : Fin 6 → ℕ := ![2,3,1,1,2,2]
def eg : Fin 6 → ℕ := ![2,1,1,3,2,2]
def es : Fin 6 → ℕ := ![2,3,3,3,4,2]
def et : Fin 6 → ℕ := ![2,3,3,3,2,4]

lemma one_c (s : Fin 6) : ch1 s 0 0 = 2 ^ ec s := by
  fin_cases s <;> simp [ch1, ec, sg1] <;> norm_num
lemma one_a (s : Fin 6) : ∑ l, ch1 s l 0 = 2 ^ ea s := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> simp [ch1, ea, sg1, Prod.ext_iff] <;> norm_num
lemma one_b (s : Fin 6) : ∑ l, ch1 s 0 l = 2 ^ eb s := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> simp [ch1, eb, sg1, Prod.ext_iff] <;> norm_num
lemma one_g (s : Fin 6) : ∑ l, ch1 s l l = 2 ^ eg s := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> simp [ch1, eg, sg1, Prod.ext_iff] <;> norm_num
lemma one_s (s : Fin 6) : ∑ l, ∑ m, ch1 s l m = 2 ^ es s := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> simp [ch1, es, sg1, Prod.ext_iff] <;> norm_num
lemma one_t (s : Fin 6) : ∑ l, ∑ m, sg1 l m * ch1 s l m = 2 ^ et s := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases s <;> simp [ch1, et, sg1, Prod.ext_iff] <;> norm_num

/-- left and right halves of a block -/
def Lp {h : ℕ} (p : PV (h + h)) : PV h := fun i => p (Fin.castAdd h i)
def Rp {h : ℕ} (p : PV (h + h)) : PV h := fun i => p (Fin.natAdd h i)

/-- product of characters on the two halves -/
noncomputable def FF {h : ℕ} (s s' : Fin 6) (p q : PV (h + h)) : ℝ :=
  chi s (Lp p) (Lp q) * chi s' (Rp p) (Rp q)

lemma FF_eq {h : ℕ} (s s' : Fin 6) (p q : PV (h + h)) : FF s s' p q =
    ∏ i, ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) (p i) (q i) := by
  rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]; rfl

lemma FF_same {h : ℕ} (s : Fin 6) (p q : PV (h + h)) : FF s s p q = chi s p q := by
  rw [chi, Fin.prod_univ_add]; rfl

lemma prod_app {h : ℕ} (s s' : Fin 6) (g : Fin 6 → ℝ) (e : Fin 6 → ℕ) (hg : ∀ s, g s = 2 ^ e s) :
    ∏ i, g (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) = ((2 : ℝ) ^ h) ^ (e s + e s') := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, hg, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm h, mul_comm h]

section sums
variable {h : ℕ} (s s' : Fin 6)
lemma FF00 : FF s s' (0 : PV (h + h)) 0 = ((2 : ℝ) ^ h) ^ (ec s + ec s') := by
  rw [FF_eq]; exact prod_app s s' (fun s => ch1 s 0 0) ec one_c
lemma FFa : ∑ x : PV (h + h), FF s s' x 0 = ((2 : ℝ) ^ h) ^ (ea s + ea s') := by
  simp only [FF_eq]
  exact (prodsum (fun i l => ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) l 0)).trans
    (prod_app s s' (fun s => ∑ l, ch1 s l 0) ea one_a)
lemma FFb : ∑ x : PV (h + h), FF s s' 0 x = ((2 : ℝ) ^ h) ^ (eb s + eb s') := by
  simp only [FF_eq]
  exact (prodsum (fun i l => ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) 0 l)).trans
    (prod_app s s' (fun s => ∑ l, ch1 s 0 l) eb one_b)
lemma FFg : ∑ x : PV (h + h), FF s s' x x = ((2 : ℝ) ^ h) ^ (eg s + eg s') := by
  simp only [FF_eq]
  exact (prodsum (fun i l => ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) l l)).trans
    (prod_app s s' (fun s => ∑ l, ch1 s l l) eg one_g)
lemma FFs : ∑ x : PV (h + h), ∑ y : PV (h + h), FF s s' x y = ((2 : ℝ) ^ h) ^ (es s + es s') := by
  simp only [FF_eq]
  exact (prodsum2 (fun i l => ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) l)).trans
    (prod_app s s' (fun s => ∑ l, ∑ m, ch1 s l m) es one_s)
lemma FFt : ∑ x : PV (h + h), ∑ y : PV (h + h), sg x y * FF s s' x y =
    ((2 : ℝ) ^ h) ^ (et s + et s') := by
  simp only [FF_eq]
  exact (prodsum3 (fun i l => ch1 (Fin.append (fun _ : Fin h => s) (fun _ : Fin h => s') i) l)).trans
    (prod_app s s' (fun s => ∑ l, ∑ m, sg1 l m * ch1 s l m) et one_t)
end sums

/-! type values of a pair of half characters -/
noncomputable def W0 (d : ℝ) (s s' : Fin 6) : ℝ := d ^ (ec s + ec s')
noncomputable def Wp (d : ℝ) (s s' : Fin 6) : ℝ := (d ^ (ea s + ea s') - d ^ (ec s + ec s')) / (d ^ 4 - 1)
noncomputable def Wq (d : ℝ) (s s' : Fin 6) : ℝ := (d ^ (eb s + eb s') - d ^ (ec s + ec s')) / (d ^ 4 - 1)
noncomputable def Wd (d : ℝ) (s s' : Fin 6) : ℝ := (d ^ (eg s + eg s') - d ^ (ec s + ec s')) / (d ^ 4 - 1)
noncomputable def Wc (d : ℝ) (s s' : Fin 6) : ℝ :=
  ((d ^ (es s + es s') + d ^ (et s + et s')) / 2 - (d ^ (ea s + ea s') + d ^ (eb s + eb s') +
    d ^ (eg s + eg s') - 2 * d ^ (ec s + ec s'))) / ((d ^ 8 + d ^ 4) / 2 - (3 * d ^ 4 - 2))
noncomputable def Wa (d : ℝ) (s s' : Fin 6) : ℝ :=
  ((d ^ (es s + es s') - d ^ (et s + et s')) / 2) / ((d ^ 8 - d ^ 4) / 2)

/-- first-layer coefficients -/
noncomputable def tc (d : ℝ) (s s' r : Fin 6) : ℝ :=
  if s = s' then (if r = s then 1 else 0) else
    tt (d ^ 2) (W0 d s s') (Wp d s s') (Wq d s s') (Wd d s s') (Wc d s s') (Wa d s s') r

lemma layer1 {h : ℕ} (hh : 1 ≤ h) [Fintype (CliffordLabel (h + h))] (s s' : Fin 6)
    (p q : PV (h + h)) : MF (FF s s') p q = ∑ r, tc (2 ^ h) s s' r * chi r p q := by
  by_cases hs : s = s'
  · subst hs
    have hN : (Fintype.card (CliffordLabel (h + h)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 : ∀ c : CliffordLabel (h + h), FF s s (aL c p) (aL c q) = chi s p q := fun c => by
      rw [FF_same, chi_inv _ _ _ (aL_spec c)]
    simp only [MF, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tc, if_true, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    field_simp
  · set d : ℝ := 2 ^ h with hd
    have hd2 : 2 ≤ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hh
    have hD : (2 : ℝ) ^ (h + h) = d ^ 2 := by rw [pow_add, ← hd]; ring
    have hN : (4 : ℝ) ^ (h + h) = d ^ 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, hD]; ring
    have hd4 : 16 ≤ d ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hd2 4]
    have n1 : d ^ 4 - 1 ≠ 0 := by linarith
    have n2 : (d ^ 8 + d ^ 4) / 2 - (3 * d ^ 4 - 2) ≠ 0 := by
      have : (d ^ 8 + d ^ 4) / 2 - (3 * d ^ 4 - 2) = (d ^ 4 - 1) * (d ^ 4 - 4) / 2 := by ring
      rw [this]; have h3 : d ^ 4 - 4 ≠ 0 := by linarith
      positivity
    have n3 : (d ^ 8 - d ^ 4) / 2 ≠ 0 := by
      have : (d ^ 8 - d ^ 4) / 2 = d ^ 4 * (d ^ 4 - 1) / 2 := by ring
      rw [this]; have : d ^ 4 ≠ 0 := by positivity
      positivity
    have key := decomp (MF (FF (h := h) s s')) (v00 := W0 d s s') (vp0 := Wp d s s')
      (v0q := Wq d s s') (vpp := Wd d s s') (vc := Wc d s s') (va := Wa d s s')
      (by rw [val00, FF00]; rfl)
      (fun p hp => by
        have := valp0 (FF s s') hp; rw [hN, FFa, FF00] at this
        rw [Wp, eq_div_iff n1]; exact this)
      (fun p hp => by
        have := val0q (FF s s') hp; rw [hN, FFb, FF00] at this
        rw [Wq, eq_div_iff n1]; exact this)
      (fun p hp => by
        have := valpp (FF s s') hp; rw [hN, FFg, FF00] at this
        rw [Wd, eq_div_iff n1]; exact this)
      (fun p q hp hq hpq hs => by
        have := valcw (FF s s') 1 hp hq hpq (by rw [hs]; norm_num) (by norm_num)
        rw [hN, FFa, FFb, FFg, FF00, FFs, FFt] at this
        rw [Wc, eq_div_iff n2]; linear_combination this)
      (fun p q hp hq hpq hs => by
        have := valcw (FF s s') (-1) hp hq hpq (by rw [hs]; norm_num) (by norm_num)
        rw [hN, FFa, FFb, FFg, FF00, FFs, FFt] at this
        rw [Wa, eq_div_iff n3]; linear_combination this) p q
    rw [key, hD]
    exact Finset.sum_congr rfl fun r _ => by rw [tc, if_neg hs]
end TL

end

section

namespace TL
section run
variable {S : Type} [Fintype S] [DecidableEq S]

/-- transfer recursion -/
def run (B : ℕ → S → S → ℝ) (y : S → ℝ) : ℕ → S → ℝ
  | 0 => y
  | t + 1 => fun s' => ∑ s, run B y t s * B t s s'

lemma run_front (B : ℕ → S → S → ℝ) (y : S → ℝ) (t : ℕ) :
    run B y (t + 1) = run (fun i => B (i + 1)) (fun s' => ∑ s, y s * B 0 s s') t := by
  induction t with
  | zero => rfl
  | succ t ih => funext s'; change ∑ s, run B y (t + 1) s * B (t + 1) s s' = _; rw [ih]; rfl

lemma run_path (m : ℕ) (B : ℕ → S → S → ℝ) (y g : S → ℝ) :
    ∑ s0, ∑ w : Fin m → S, y s0 * (∏ j : Fin m, B j ((Fin.cons s0 w : Fin (m + 1) → S) j.castSucc) (w j)) *
      g ((Fin.cons s0 w : Fin (m + 1) → S) (Fin.last m)) = ∑ s, run B y m s * g s := by
  induction m generalizing B y with
  | zero => simp [run]
  | succ m ih =>
    rw [run_front, ← ih]
    simp only [sum_cons (X := S), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s0 _ => ?_
    rw [Fin.prod_univ_succ]
    have e1 : ∀ j : Fin m, (Fin.cons s0 (Fin.cons s1 w : Fin (m + 1) → S) : Fin (m + 2) → S) j.succ.castSucc =
        (Fin.cons s1 w : Fin (m + 1) → S) j.castSucc := by
      intro j; rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e2 : (Fin.cons s0 (Fin.cons s1 w : Fin (m + 1) → S) : Fin (m + 2) → S) (Fin.last (m + 1)) =
        (Fin.cons s1 w : Fin (m + 1) → S) (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    simp only [e1, e2, Fin.cons_succ, Fin.val_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.val_zero]
    ring

/-- cyclic sums as traces of the recursion -/
lemma run_cyc (m : ℕ) (B : ℕ → S → S → ℝ) :
    ∑ w : Fin (m + 1) → S, ∏ j : Fin (m + 1), B j (w ((finRotate (m + 1)).symm j)) (w j) =
      ∑ s0, run B (fun s => if s = s0 then 1 else 0) (m + 1) s0 := by
  have h1 : ∀ s0, run B (fun s => if s = s0 then 1 else 0) (m + 1) s0 =
      ∑ w : Fin (m + 1) → S, (∏ j : Fin (m + 1), B j ((Fin.cons s0 w : Fin (m + 2) → S) j.castSucc) (w j)) *
        (if w (Fin.last m) = s0 then 1 else 0) := by
    intro s0
    have := run_path (m + 1) B (fun s => if s = s0 then 1 else 0) (fun s => if s = s0 then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← this, Finset.sum_eq_single s0]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Fin.succ_last, Fin.cons_succ]; simp
    · intro s _ hs; simp [hs]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  refine Fin.cases ?_ (fun i => ?_) j
  · have : (finRotate (m + 1)).symm 0 = Fin.last m := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    rw [this]; simp
  · have : (finRotate (m + 1)).symm i.succ = i.castSucc := by
      rw [Equiv.symm_apply_eq, finRotate_succ_apply]
      exact (Fin.coeSucc_eq_succ).symm
    rw [this, ← Fin.succ_castSucc, Fin.cons_succ]
end run

/-- entry bounds for the six-state transfer matrices -/
structure RB (d K : ℝ) (z : Bool) (B : Fin 6 → Fin 6 → ℝ) : Prop where
  nn : ∀ s s', 0 ≤ B s s'
  NN : ∀ s', 2 ≤ s' → B 2 s' + B 3 s' + B 4 s' + B 5 s' ≤ if z then 2.1 else 1 + K / d
  HN : ∀ s', 2 ≤ s' → B 0 s' + B 1 s' ≤ if z then 1.1 * d else 1.1 / d
  NH : ∀ s', s' < 2 → B 2 s' + B 3 s' + B 4 s' + B 5 s' ≤ if z then 2.1 * d else 2.1 / d
  HH : ∀ s', s' < 2 → B 0 s' + B 1 s' ≤ if z then 1.1 * d ^ 2 else 0

/-- the two-state matrices -/
noncomputable def A2 (d : ℝ) (z : Bool) (s s' : Fin 2) : ℝ :=
  if z then d ^ (s.val + s'.val) else
    if s = 0 ∧ s' = 0 then 1 else if s = 1 ∧ s' = 1 then 0 else d / (d ^ 2 + 1)

/-- bounded vectors -/
def Yb (y : Fin 6 → ℝ) (u w : ℝ) : Prop :=
  (∀ s, 0 ≤ y s) ∧ (∀ s, 2 ≤ s → y s ≤ u) ∧ (∀ s, s < 2 → y s ≤ w)

lemma Yb.mono {y : Fin 6 → ℝ} {u w u' w' : ℝ} (h : Yb y u w) (h1 : u ≤ u') (h2 : w ≤ w') : Yb y u' w' :=
  ⟨h.1, fun s hs => (h.2.1 s hs).trans h1, fun s hs => (h.2.2 s hs).trans h2⟩

lemma Yb.step {d K : ℝ} {z : Bool} {B : Fin 6 → Fin 6 → ℝ} (hB : RB d K z B) {y : Fin 6 → ℝ}
    {u w : ℝ} (h : Yb y u w) :
    Yb (fun s' => ∑ s, y s * B s s')
      (u * (if z then 2.1 else 1 + K / d) + w * (if z then 1.1 * d else 1.1 / d))
      (u * (if z then 2.1 * d else 2.1 / d) + w * (if z then 1.1 * d ^ 2 else 0)) := by
  have hu : 0 ≤ u := (h.1 2).trans (h.2.1 2 (by decide))
  have hw : 0 ≤ w := (h.1 0).trans (h.2.2 0 (by decide))
  have key : ∀ s', ∑ s, y s * B s s' ≤ u * (B 2 s' + B 3 s' + B 4 s' + B 5 s') + w * (B 0 s' + B 1 s') := by
    intro s'
    rw [Fin.sum_univ_six]
    have a0 := mul_le_mul_of_nonneg_right (h.2.2 0 (by decide)) (hB.nn 0 s')
    have a1 := mul_le_mul_of_nonneg_right (h.2.2 1 (by decide)) (hB.nn 1 s')
    have a2 := mul_le_mul_of_nonneg_right (h.2.1 2 (by decide)) (hB.nn 2 s')
    have a3 := mul_le_mul_of_nonneg_right (h.2.1 3 (by decide)) (hB.nn 3 s')
    have a4 := mul_le_mul_of_nonneg_right (h.2.1 4 (by decide)) (hB.nn 4 s')
    have a5 := mul_le_mul_of_nonneg_right (h.2.1 5 (by decide)) (hB.nn 5 s')
    linarith
  refine ⟨fun s' => Finset.sum_nonneg fun s _ => mul_nonneg (h.1 s) (hB.nn s s'), fun s' hs => ?_, fun s' hs => ?_⟩
  · exact (key s').trans (add_le_add (mul_le_mul_of_nonneg_left (hB.NN s' hs) hu)
      (mul_le_mul_of_nonneg_left (hB.HN s' hs) hw))
  · exact (key s').trans (add_le_add (mul_le_mul_of_nonneg_left (hB.NH s' hs) hu)
      (mul_le_mul_of_nonneg_left (hB.HH s' hs) hw))

/-- lower bounds for the two-state vector -/
def Nb (n : Fin 2 → ℝ) (a b : ℝ) : Prop := a ≤ n 0 ∧ b ≤ n 1

lemma Nb.mono {n : Fin 2 → ℝ} {a b a' b' : ℝ} (h : Nb n a b) (h1 : a' ≤ a) (h2 : b' ≤ b) : Nb n a' b' :=
  ⟨h1.trans h.1, h2.trans h.2⟩

lemma Nb.stepT {d : ℝ} (hd : 0 ≤ d) {n : Fin 2 → ℝ} {a b : ℝ} (h : Nb n a b) :
    Nb (fun s' => ∑ s, n s * A2 d true s s') (a + d * b) (d * (a + d * b)) := by
  constructor <;> simp only [Fin.sum_univ_two, A2, if_true] <;> norm_num
  · nlinarith [h.1, mul_le_mul_of_nonneg_left h.2 hd]
  · nlinarith [mul_le_mul_of_nonneg_left h.1 hd, mul_le_mul_of_nonneg_left h.2 (mul_nonneg hd hd)]

lemma Nb.stepF {d : ℝ} (hd : 1000 ≤ d) {n : Fin 2 → ℝ} {a b : ℝ} (h : Nb n a b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Nb (fun s' => ∑ s, n s * A2 d false s s') (a + 0.99 / d * b) (0.99 / d * a) := by
  have h1 : 0.99 / d ≤ d / (d ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have h2 : 0 ≤ 0.99 / d := by have : 0 < d := by linarith
                               positivity
  constructor <;> simp only [Fin.sum_univ_two, A2, Bool.false_eq_true, if_false] <;> simp
  · have := mul_le_mul h.2 h1 h2 (hb.trans h.2)
    linarith [h.1]
  · have := mul_le_mul h.1 h1 h2 (ha.trans h.1)
    linarith

/-- the comparison invariant -/
def Md (d c : ℝ) (y : Fin 6 → ℝ) (n : Fin 2 → ℝ) : Prop :=
  ∃ v : ℝ, 0 < v ∧
    ((Yb y (c * v ^ 2) (c * d * v ^ 2) ∧ Nb n v (d * v)) ∨
     (Yb y (2.1 * c * v ^ 2) (2.2 * c * v ^ 2 / d) ∧ Nb n (1.9 * v) (0.9 * v / d)) ∨
     (Yb y (2.1 * c * v ^ 2) (4.5 * c * v ^ 2 / d) ∧ Nb n (1.9 * v) (1.85 * v / d)))

lemma Md.step {d K c : ℝ} (hd : 1000 ≤ d) (hK : 0 ≤ K) (hc : 0 ≤ c) {z : Bool} {B : Fin 6 → Fin 6 → ℝ}
    (hB : RB d K z B) {y : Fin 6 → ℝ} {n : Fin 2 → ℝ} (h : Md d c y n) :
    Md d (c * (1 + (K + 1) / d)) (fun s' => ∑ s, y s * B s s') (fun s' => ∑ s, n s * A2 d z s s') := by
  have hd0 : 0 < d := by linarith
  obtain ⟨v, hv, h⟩ := h
  have hcv : 0 ≤ c * v ^ 2 := by positivity
  have hr : 0 ≤ (K + 1) / d := by positivity
  have hKd : (K + 1) / d = K / d + 1 / d := by ring
  have hKd0 : 0 ≤ K / d := by positivity
  have h1d : 1 / d ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hd
  have h1d0 : 0 < 1 / d := by positivity
  have hdd : 1 / d * d = 1 := by field_simp
  cases z with
  | false =>
    rcases h with ⟨hy, hn⟩ | ⟨hy, hn⟩ | ⟨hy, hn⟩
    · refine ⟨v, hv, Or.inr (Or.inl ⟨(hy.step hB).mono ?_ ?_, (hn.stepF hd hv.le (by positivity)).mono ?_ ?_⟩)⟩
      · simp only [Bool.false_eq_true, if_false]
        have : c * d * v ^ 2 * (1.1 / d) = 1.1 * (c * v ^ 2) := by field_simp
        rw [this, hKd]; nlinarith [mul_nonneg hcv hKd0, mul_nonneg hcv h1d0.le]
      · simp only [Bool.false_eq_true, if_false, mul_zero, add_zero]
        have e : c * v ^ 2 * (2.1 / d) = 2.1 * (c * v ^ 2) * (1 / d) := by ring
        have e2 : 2.2 * (c * (1 + (K + 1) / d)) * v ^ 2 / d = 2.2 * (c * v ^ 2) * (1 + (K + 1) / d) * (1 / d) := by ring
        rw [e, e2]
        refine mul_le_mul_of_nonneg_right ?_ h1d0.le
        nlinarith [mul_nonneg hcv hr]
      · have : 0.99 / d * (d * v) = 0.99 * v := by field_simp
        rw [this]; linarith
      · have : 0.99 / d * v = 0.99 * v * (1 / d) := by ring
        rw [this, show 0.9 * v / d = 0.9 * v * (1 / d) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) h1d0.le
    all_goals
      refine ⟨v, hv, Or.inr (Or.inr ⟨(hy.step hB).mono ?_ ?_, (hn.stepF hd (by positivity) (by positivity)).mono ?_ ?_⟩)⟩
      · simp only [Bool.false_eq_true, if_false]
        have e3 : ∀ k : ℝ, k * c * v ^ 2 / d * (1.1 / d) = k * 1.1 * (c * v ^ 2) * (1 / d) * (1 / d) := by
          intro k; ring
        rw [e3, hKd]
        have : (c * v ^ 2) * (1 / d) * (1 / d) ≤ (c * v ^ 2) * (1 / d) * (1 / 1000) :=
          mul_le_mul_of_nonneg_left h1d (by positivity)
        nlinarith [mul_nonneg hcv h1d0.le]
      · simp only [Bool.false_eq_true, if_false, mul_zero, add_zero]
        have e : 2.1 * c * v ^ 2 * (2.1 / d) = 4.41 * (c * v ^ 2) * (1 / d) := by ring
        have e2 : 4.5 * (c * (1 + (K + 1) / d)) * v ^ 2 / d = 4.5 * (c * v ^ 2) * (1 + (K + 1) / d) * (1 / d) := by ring
        rw [e, e2]
        refine mul_le_mul_of_nonneg_right ?_ h1d0.le
        nlinarith [mul_nonneg hcv hr]
      · have : ∀ k : ℝ, 0 ≤ k → 0 ≤ 0.99 / d * (k * v / d) := fun k hk => by positivity
        first
          | linarith [this 0.9 (by norm_num)]
          | linarith [this 1.85 (by norm_num)]
      · have : 0.99 / d * (1.9 * v) = 1.881 * v * (1 / d) := by ring
        rw [this, show 1.85 * v / d = 1.85 * v * (1 / d) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) h1d0.le
  | true =>
    have hcc : c ≤ c * (1 + (K + 1) / d) := by nlinarith [mul_nonneg hc hr]
    rcases h with ⟨hy, hn⟩ | ⟨hy, hn⟩ | ⟨hy, hn⟩
    · refine ⟨v + d * (d * v), by positivity, Or.inl ⟨(hy.step hB).mono ?_ ?_, hn.stepT hd0.le⟩⟩
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hcc (by positivity))
        have : c * v ^ 2 * 2.1 + c * d * v ^ 2 * (1.1 * d) = c * v ^ 2 * (2.1 + 1.1 * d ^ 2) := by ring
        rw [this, show c * (v + d * (d * v)) ^ 2 = c * v ^ 2 * (1 + d ^ 2) ^ 2 by ring]
        refine mul_le_mul_of_nonneg_left ?_ hcv
        nlinarith [sq_nonneg (d ^ 2), mul_self_nonneg d]
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hd0.le) (by positivity))
        have : c * v ^ 2 * (2.1 * d) + c * d * v ^ 2 * (1.1 * d ^ 2) = c * v ^ 2 * d * (2.1 + 1.1 * d ^ 2) := by ring
        rw [this, show c * d * (v + d * (d * v)) ^ 2 = c * v ^ 2 * d * (1 + d ^ 2) ^ 2 by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sq_nonneg (d ^ 2), mul_self_nonneg d]
    · refine ⟨2.8 * v, by positivity, Or.inl ⟨(hy.step hB).mono ?_ ?_, (hn.stepT hd0.le).mono ?_ ?_⟩⟩
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hcc (by positivity))
        have : 2.2 * c * v ^ 2 / d * (1.1 * d) = 2.42 * (c * v ^ 2) := by field_simp; ring
        rw [this]; nlinarith
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hd0.le) (by positivity))
        have : 2.2 * c * v ^ 2 / d * (1.1 * d ^ 2) = 2.42 * (c * v ^ 2) * d := by field_simp; ring
        rw [this]; nlinarith [mul_nonneg hcv hd0.le]
      · have : d * (0.9 * v / d) = 0.9 * v := by field_simp
        rw [this]; linarith
      · have : d * (0.9 * v / d) = 0.9 * v := by field_simp
        rw [this]; nlinarith
    · refine ⟨3.75 * v, by positivity, Or.inl ⟨(hy.step hB).mono ?_ ?_, (hn.stepT hd0.le).mono ?_ ?_⟩⟩
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hcc (by positivity))
        have : 4.5 * c * v ^ 2 / d * (1.1 * d) = 4.95 * (c * v ^ 2) := by field_simp; ring
        rw [this]; nlinarith
      · simp only [if_true]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hd0.le) (by positivity))
        have : 4.5 * c * v ^ 2 / d * (1.1 * d ^ 2) = 4.95 * (c * v ^ 2) * d := by field_simp; ring
        rw [this]; nlinarith [mul_nonneg hcv hd0.le]
      · have : d * (1.85 * v / d) = 1.85 * v := by field_simp
        rw [this]; linarith
      · have : d * (1.85 * v / d) = 1.85 * v := by field_simp
        rw [this]; nlinarith
end TL

end

section

section part_T7

namespace TL

noncomputable def EM (d : ℝ) (s t : Fin 6) : ℝ :=
  1.02 * (d ^ (es s + es t) + d ^ (et s + et t)) + 2.04 * (d ^ (ea s + ea t) + d ^ (eb s + eb t) +
    d ^ (eg s + eg t) + 2 * d ^ (ec s + ec t))
/-- `d^10` times a bound for the open entries -/
noncomputable def E0 (d : ℝ) (s t : Fin 6) : ℝ :=
  1.01 * (d ^ (ea s + ea t) + d ^ (eg s + eg t)) * d ^ 4 + 2 * EM d s t + EM d s t * d ^ 2
noncomputable def E1 (d : ℝ) (s t : Fin 6) : ℝ :=
  E0 d s t + 1.01 * d ^ (eb s + eb t) * d ^ 6 + EM d s t * d ^ 2 + d ^ (ec s + ec t) * d ^ 8 +
    1.01 * (d ^ (ea s + ea t) + d ^ (eb s + eb t) + d ^ (eg s + eg t)) * d ^ 4 + 2 * EM d s t

lemma expo : ∀ s t : Fin 6, ec s + ec t ≤ ea s + ea t ∧ ec s + ec t ≤ eb s + eb t ∧
    ec s + ec t ≤ eg s + eg t := by decide

lemma sgl {d : ℝ} (hd : 1000 ≤ d) {i j : ℕ} (hij : j ≤ i) :
    |(d ^ i - d ^ j) / (d ^ 4 - 1)| ≤ 1.01 * d ^ i / d ^ 4 := by
  have h1 : d ^ j ≤ d ^ i := pow_le_pow_right₀ (by linarith) hij
  have h2 : (1000 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
  have h3 : 0 < d ^ j := by have : 0 < d := by linarith
                            positivity
  rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]
  have h4 : 0 ≤ d ^ i := by linarith
  nlinarith [mul_nonneg h4 (show 0 ≤ d ^ 4 - 1000 ^ 4 by linarith), mul_nonneg h3.le (show (0:ℝ) ≤ d ^ 4 by linarith)]

lemma estC {d : ℝ} (hd : 1000 ≤ d) (s t : Fin 6) : |Wc d s t| ≤ EM d s t / d ^ 8 := by
  have hd0 : 0 < d := by linarith
  have h2 : (1000 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
  have hden : d ^ 8 / 2.04 ≤ (d ^ 8 + d ^ 4) / 2 - (3 * d ^ 4 - 2) := by
    have : d ^ 8 = d ^ 4 * d ^ 4 := by ring
    rw [this]
    have h3 : 1000 * d ^ 4 ≤ d ^ 4 * d ^ 4 :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) h2) (by positivity)
    have h4 : 0 ≤ d ^ 4 := by positivity
    generalize d ^ 4 * d ^ 4 = Y at *
    generalize d ^ 4 = X at *
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hd8 : 0 < d ^ 8 := by positivity
  rw [Wc, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
  have hnum : |(d ^ (es s + es t) + d ^ (et s + et t)) / 2 - (d ^ (ea s + ea t) + d ^ (eb s + eb t) +
    d ^ (eg s + eg t) - 2 * d ^ (ec s + ec t))| ≤ EM d s t / 2.04 := by
    unfold EM
    have a1 : 0 ≤ d ^ (es s + es t) := by positivity
    have a2 : 0 ≤ d ^ (et s + et t) := by positivity
    have a3 : 0 ≤ d ^ (ea s + ea t) := by positivity
    have a4 : 0 ≤ d ^ (eb s + eb t) := by positivity
    have a5 : 0 ≤ d ^ (eg s + eg t) := by positivity
    have a6 : 0 ≤ d ^ (ec s + ec t) := by positivity
    rw [show ∀ S T a b g c : ℝ, (1.02 * (S + T) + 2.04 * (a + b + g + 2 * c)) / 2.04 =
      (S + T) / 2 + (a + b + g + 2 * c) from fun S T a b g c => by ring]
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ (EM d s t / 2.04) / (d ^ 8 / 2.04) :=
        div_le_div₀ ((abs_nonneg _).trans hnum) hnum (by positivity) hden
    _ = _ := by field_simp

lemma estA {d : ℝ} (hd : 1000 ≤ d) (s t : Fin 6) : |Wa d s t| ≤ EM d s t / d ^ 8 := by
  have hd0 : 0 < d := by linarith
  have h2 : (1000 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
  have hden : d ^ 8 / 2.04 ≤ (d ^ 8 - d ^ 4) / 2 := by
    have : d ^ 8 = d ^ 4 * d ^ 4 := by ring
    rw [this]
    have h3 : 1000 * d ^ 4 ≤ d ^ 4 * d ^ 4 :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) h2) (by positivity)
    have h4 : 0 ≤ d ^ 4 := by positivity
    generalize d ^ 4 * d ^ 4 = Y at *
    generalize d ^ 4 = X at *
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hd8 : 0 < d ^ 8 := by positivity
  rw [Wa, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden)]
  have hnum : |(d ^ (es s + es t) - d ^ (et s + et t)) / 2| ≤ EM d s t / 2.04 := by
    unfold EM
    have a1 : 0 ≤ d ^ (es s + es t) := by positivity
    have a2 : 0 ≤ d ^ (et s + et t) := by positivity
    have a3 : 0 ≤ d ^ (ea s + ea t) := by positivity
    have a4 : 0 ≤ d ^ (eb s + eb t) := by positivity
    have a5 : 0 ≤ d ^ (eg s + eg t) := by positivity
    have a6 : 0 ≤ d ^ (ec s + ec t) := by positivity
    rw [show ∀ S T a b g c : ℝ, (1.02 * (S + T) + 2.04 * (a + b + g + 2 * c)) / 2.04 =
      (S + T) / 2 + (a + b + g + 2 * c) from fun S T a b g c => by ring]
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ (EM d s t / 2.04) / (d ^ 8 / 2.04) :=
        div_le_div₀ ((abs_nonneg _).trans hnum) hnum (by positivity) hden
    _ = _ := by field_simp

lemma half_abs {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |(x + y) / 2| + |(x - y) / 2| ≤ M := by
  rw [abs_le] at hx hy
  rcases abs_cases ((x + y) / 2) with h | h <;> rcases abs_cases ((x - y) / 2) with h' | h' <;> linarith

/-- sum of the free coefficients -/
noncomputable def b0 (d : ℝ) (s t : Fin 6) : ℝ :=
  |tc d s t 2| + |tc d s t 3| + |tc d s t 4| + |tc d s t 5|
noncomputable def b1 (d : ℝ) (s t : Fin 6) : ℝ :=
  d ^ 2 * |tc d s t 0| + d ^ 2 * |tc d s t 1| + b0 d s t

lemma b0_le {d : ℝ} (hd : 1000 ≤ d) {s t : Fin 6} (hst : s ≠ t) : b0 d s t ≤ E0 d s t / d ^ 10 := by
  have hd0 : 0 < d := by linarith
  have hD : 0 < d ^ 2 := by positivity
  have p1 : |Wp d s t| ≤ _ := sgl hd (expo s t).1
  have p3 : |Wd d s t| ≤ _ := sgl hd (expo s t).2.2
  have p4 := estC hd s t
  have p5 := estA hd s t
  have q := half_abs p4 p5
  simp only [b0, tc, if_neg hst, tt]
  have t2 : |(Wp d s t - Wc d s t) / d ^ 2| ≤ (|Wp d s t| + |Wc d s t|) / d ^ 2 := by
    rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right (abs_sub _ _) hD.le
  have t3 : |(Wd d s t - Wc d s t) / d ^ 2| ≤ (|Wd d s t| + |Wc d s t|) / d ^ 2 := by
    rw [abs_div, abs_of_pos hD]; exact div_le_div_of_nonneg_right (abs_sub _ _) hD.le
  have t2' := t2.trans (div_le_div_of_nonneg_right (add_le_add p1 p4) hD.le)
  have t3' := t3.trans (div_le_div_of_nonneg_right (add_le_add p3 p4) hD.le)
  have e : E0 d s t / d ^ 10 = (1.01 * d ^ (ea s + ea t) / d ^ 4 + EM d s t / d ^ 8) / d ^ 2 +
      (1.01 * d ^ (eg s + eg t) / d ^ 4 + EM d s t / d ^ 8) / d ^ 2 + EM d s t / d ^ 8 := by
    unfold E0; field_simp; ring
  rw [e]; linarith

lemma b1_le {d : ℝ} (hd : 1000 ≤ d) {s t : Fin 6} (hst : s ≠ t) : b1 d s t ≤ E1 d s t / d ^ 10 := by
  have hd0 : 0 < d := by linarith
  have hD : 0 < d ^ 2 := by positivity
  have p0 : |W0 d s t| = d ^ (ec s + ec t) := abs_of_nonneg (by unfold W0; positivity)
  have p1 : |Wp d s t| ≤ _ := sgl hd (expo s t).1
  have p2 : |Wq d s t| ≤ _ := sgl hd (expo s t).2.1
  have p3 : |Wd d s t| ≤ _ := sgl hd (expo s t).2.2
  have p4 := estC hd s t
  have h0 := b0_le hd hst
  have t1 : d ^ 2 * |tc d s t 1| ≤ |Wq d s t| + |Wc d s t| := by
    simp only [tc, if_neg hst, tt]
    rw [abs_div, abs_of_pos hD, mul_div_cancel₀ _ hD.ne']; exact abs_sub _ _
  have t0 : d ^ 2 * |tc d s t 0| ≤ (|W0 d s t| + |Wp d s t| + |Wq d s t| + |Wd d s t| + 2 * |Wc d s t|) / d ^ 2 := by
    simp only [tc, if_neg hst, tt]
    rw [abs_div, abs_of_pos (show 0 < (d ^ 2) ^ 2 by positivity)]
    have : d ^ 2 * (|W0 d s t - Wp d s t - Wq d s t - Wd d s t + 2 * Wc d s t| / (d ^ 2) ^ 2) =
        |W0 d s t - Wp d s t - Wq d s t - Wd d s t + 2 * Wc d s t| / d ^ 2 := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hD.le
    have h2 : |2 * Wc d s t| = 2 * |Wc d s t| := by rw [abs_mul]; norm_num
    rw [← h2]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
      (add_le_add_left (abs_sub _ _) _)) _)) _)
  have t0' : d ^ 2 * |tc d s t 0| ≤ (d ^ (ec s + ec t) + 1.01 * d ^ (ea s + ea t) / d ^ 4 +
      1.01 * d ^ (eb s + eb t) / d ^ 4 + 1.01 * d ^ (eg s + eg t) / d ^ 4 + 2 * (EM d s t / d ^ 8)) / d ^ 2 :=
    t0.trans (div_le_div_of_nonneg_right (by linarith) hD.le)
  have e : E1 d s t / d ^ 10 = E0 d s t / d ^ 10 + (1.01 * d ^ (eb s + eb t) / d ^ 4 + EM d s t / d ^ 8) +
      (d ^ (ec s + ec t) + 1.01 * d ^ (ea s + ea t) / d ^ 4 +
      1.01 * d ^ (eb s + eb t) / d ^ 4 + 1.01 * d ^ (eg s + eg t) / d ^ 4 + 2 * (EM d s t / d ^ 8)) / d ^ 2 := by
    unfold E1; field_simp; ring
  rw [e, b1]; linarith

lemma b01_zero {d : ℝ} (r : Fin 6) (hr : 2 ≤ r) : tc d 0 1 r = 0 ∧ tc d 1 0 r = 0 := by
  have h1 : Wp d 0 1 = 0 := by simp [Wp, ea, ec]
  have h2 : Wd d 0 1 = 0 := by simp [Wd, eg, ec]
  have h3 : Wc d 0 1 = 0 := by simp [Wc, ea, eb, eg, es, et, ec]; left; ring
  have h4 : Wa d 0 1 = 0 := by simp [Wa, es, et]
  have h1' : Wp d 1 0 = 0 := by simp [Wp, ea, ec]
  have h2' : Wd d 1 0 = 0 := by simp [Wd, eg, ec]
  have h3' : Wc d 1 0 = 0 := by simp [Wc, ea, eb, eg, es, et, ec]; left; ring
  have h4' : Wa d 1 0 = 0 := by simp [Wa, es, et]
  constructor
  · fin_cases r <;> simp_all [tc, tt]
  · fin_cases r <;> simp_all [tc, tt]
end TL

end part_T7

section part_T7b

namespace TL

lemma ec_0 : ec 0 = 2 := rfl
lemma ec_1 : ec 1 = 1 := rfl
lemma ec_2 : ec 2 = 1 := rfl
lemma ec_3 : ec 3 = 1 := rfl
lemma ec_4 : ec 4 = 0 := rfl
lemma ec_5 : ec 5 = 0 := rfl
lemma ea_0 : ea 0 = 2 := rfl
lemma ea_1 : ea 1 = 1 := rfl
lemma ea_2 : ea 2 = 3 := rfl
lemma ea_3 : ea 3 = 1 := rfl
lemma ea_4 : ea 4 = 2 := rfl
lemma ea_5 : ea 5 = 2 := rfl
lemma eb_0 : eb 0 = 2 := rfl
lemma eb_1 : eb 1 = 3 := rfl
lemma eb_2 : eb 2 = 1 := rfl
lemma eb_3 : eb 3 = 1 := rfl
lemma eb_4 : eb 4 = 2 := rfl
lemma eb_5 : eb 5 = 2 := rfl
lemma eg_0 : eg 0 = 2 := rfl
lemma eg_1 : eg 1 = 1 := rfl
lemma eg_2 : eg 2 = 1 := rfl
lemma eg_3 : eg 3 = 3 := rfl
lemma eg_4 : eg 4 = 2 := rfl
lemma eg_5 : eg 5 = 2 := rfl
lemma es_0 : es 0 = 2 := rfl
lemma es_1 : es 1 = 3 := rfl
lemma es_2 : es 2 = 3 := rfl
lemma es_3 : es 3 = 3 := rfl
lemma es_4 : es 4 = 4 := rfl
lemma es_5 : es 5 = 2 := rfl
lemma et_0 : et 0 = 2 := rfl
lemma et_1 : et 1 = 3 := rfl
lemma et_2 : et 2 = 3 := rfl
lemma et_3 : et 3 = 3 := rfl
lemma et_4 : et 4 = 2 := rfl
lemma et_5 : et 5 = 4 := rfl

/-- bounds for the two sizes of entries, off the diagonal; `(d²·c₀, …)` in units of `d^10` -/
def big (s t : Fin 6) : Prop := (s = 0 ∧ (t = 2 ∨ t = 3)) ∨ (s = 1 ∧ (t = 4 ∨ t = 5)) ∨
  (t = 0 ∧ (s = 2 ∨ s = 3)) ∨ (t = 1 ∧ (s = 4 ∨ s = 5))
def tiny (s t : Fin 6) : Prop := (s = 0 ∧ (t = 4 ∨ t = 5)) ∨ (s = 1 ∧ (t = 2 ∨ t = 3)) ∨
  (t = 0 ∧ (s = 4 ∨ s = 5)) ∨ (t = 1 ∧ (s = 2 ∨ s = 3))
def near (s t : Fin 6) : Prop := (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2) ∨ (s = 4 ∧ t = 5) ∨ (s = 5 ∧ t = 4)
def far (s t : Fin 6) : Prop := ((s = 2 ∨ s = 3) ∧ (t = 4 ∨ t = 5)) ∨ ((s = 4 ∨ s = 5) ∧ (t = 2 ∨ t = 3))

section
variable {e : ℝ} (he : 0 ≤ e)
include he
lemma E0_big {s t : Fin 6} (h : big s t) : E0 (1000 + e) s t ≤ 1.03 * (1000 + e) ^ 9 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E0_tiny {s t : Fin 6} (h : tiny s t) : E0 (1000 + e) s t ≤ 0.01 * (1000 + e) ^ 9 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E0_near {s t : Fin 6} (h : near s t) : E0 (1000 + e) s t ≤ 0.01 * (1000 + e) ^ 9 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E0_far {s t : Fin 6} (h : far s t) : E0 (1000 + e) s t ≤ 2.1 * (1000 + e) ^ 9 := by
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E1_big {s t : Fin 6} (h : big s t) : E1 (1000 + e) s t ≤ 1.03 * (1000 + e) ^ 11 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E1_tiny {s t : Fin 6} (h : tiny s t) : E1 (1000 + e) s t ≤ 2.1 * (1000 + e) ^ 10 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E1_near {s t : Fin 6} (h : near s t) : E1 (1000 + e) s t ≤ 1.02 * (1000 + e) ^ 10 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E1_far {s t : Fin 6} (h : far s t) : E1 (1000 + e) s t ≤ 0.01 * (1000 + e) ^ 10 := by
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  all_goals
    simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
    norm_num only
    rw [← sub_nonneg]
    ring_nf
    positivity
lemma E1_01 : E1 (1000 + e) 0 1 ≤ 2.1 * (1000 + e) ^ 11 := by
  simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
  norm_num only
  rw [← sub_nonneg]
  ring_nf
  positivity
lemma E1_10 : E1 (1000 + e) 1 0 ≤ 2.1 * (1000 + e) ^ 11 := by
  simp only [E0, E1, EM, ec_0, ec_1, ec_2, ec_3, ec_4, ec_5, ea_0, ea_1, ea_2, ea_3, ea_4, ea_5, eb_0, eb_1, eb_2, eb_3, eb_4, eb_5, eg_0, eg_1, eg_2, eg_3, eg_4, eg_5, es_0, es_1, es_2, es_3, es_4, es_5, et_0, et_1, et_2, et_3, et_4, et_5]
  norm_num only
  rw [← sub_nonneg]
  ring_nf
  positivity
end

section
variable {d : ℝ} (hd : 1000 ≤ d)
include hd
lemma B0b {s t : Fin 6} (hst : s ≠ t) {k : ℝ} (h : E0 d s t ≤ k * d ^ 9) : b0 d s t ≤ k / d := by
  have hd0 : 0 < d := by linarith
  refine (b0_le hd hst).trans ?_
  rw [div_le_div_iff₀ (by positivity) hd0]
  calc _ ≤ k * d ^ 9 * d := mul_le_mul_of_nonneg_right h hd0.le
    _ = _ := by ring
lemma B1b {s t : Fin 6} (hst : s ≠ t) {k : ℝ} (h : E1 d s t ≤ k * d ^ 10) : b1 d s t ≤ k := by
  have hd0 : 0 < d := by linarith
  refine (b1_le hd hst).trans ?_
  rw [div_le_iff₀ (by positivity)]; exact h
lemma B1b' {s t : Fin 6} (hst : s ≠ t) {k : ℝ} (h : E1 d s t ≤ k * d ^ 11) : b1 d s t ≤ k * d := by
  have hd0 : 0 < d := by linarith
  refine (b1_le hd hst).trans ?_
  rw [div_le_iff₀ (by positivity)]; exact h.trans (le_of_eq (by ring))
end

lemma b0_diag (d : ℝ) (s : Fin 6) : b0 d s s = if s < 2 then 0 else 1 := by
  fin_cases s <;> simp [b0, tc]
lemma b1_diag (d : ℝ) (s : Fin 6) : b1 d s s = if s < 2 then d ^ 2 else 1 := by
  fin_cases s <;> simp [b1, b0, tc]

/-- weighted absolute row entries -/
noncomputable def BB (d : ℝ) (z : Bool) (s t : Fin 6) : ℝ :=
  ∑ r : Fin 6, (if r < 2 then (if z then d ^ 2 else 0) else 1) * |tc d s t r|

lemma BB_f (d : ℝ) (s t : Fin 6) : BB d false s t = b0 d s t := by
  simp [BB, Fin.sum_univ_six, b0]
lemma BB_t (d : ℝ) (s t : Fin 6) : BB d true s t = b1 d s t := by
  simp [BB, Fin.sum_univ_six, b0, b1]; ring

lemma BB_RB {d : ℝ} (hd : 1000 ≤ d) (z : Bool) : RB d 5 z (BB d z) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨e, he, rfl⟩ : ∃ e, 0 ≤ e ∧ d = 1000 + e := ⟨d - 1000, by linarith, by ring⟩
  set d := 1000 + e with hdd
  have hy : 0 < d⁻¹ := by positivity
  have z01 : b0 d 0 1 = 0 := by
    simp [b0, (b01_zero (d := d) 2 (by decide)).1, (b01_zero (d := d) 3 (by decide)).1,
      (b01_zero (d := d) 4 (by decide)).1, (b01_zero (d := d) 5 (by decide)).1]
  have z10 : b0 d 1 0 = 0 := by
    simp [b0, (b01_zero (d := d) 2 (by decide)).2, (b01_zero (d := d) 3 (by decide)).2,
      (b01_zero (d := d) 4 (by decide)).2, (b01_zero (d := d) 5 (by decide)).2]
  have f0 : ∀ s t, big s t → s ≠ t → b0 d s t ≤ 1.03 * d⁻¹ := fun s t h hst =>
    (B0b hd hst (E0_big he h)).trans (le_of_eq (by ring))
  have f1 : ∀ s t, tiny s t → s ≠ t → b0 d s t ≤ 0.01 * d⁻¹ := fun s t h hst =>
    (B0b hd hst (E0_tiny he h)).trans (le_of_eq (by ring))
  have f2 : ∀ s t, near s t → s ≠ t → b0 d s t ≤ 0.01 * d⁻¹ := fun s t h hst =>
    (B0b hd hst (E0_near he h)).trans (le_of_eq (by ring))
  have f3 : ∀ s t, far s t → s ≠ t → b0 d s t ≤ 2.1 * d⁻¹ := fun s t h hst =>
    (B0b hd hst (E0_far he h)).trans (le_of_eq (by ring))
  have g0 : ∀ s t, big s t → s ≠ t → b1 d s t ≤ 1.03 * d := fun s t h hst => B1b' hd hst (E1_big he h)
  have g1 : ∀ s t, tiny s t → s ≠ t → b1 d s t ≤ 2.1 := fun s t h hst => B1b hd hst (E1_tiny he h)
  have g2 : ∀ s t, near s t → s ≠ t → b1 d s t ≤ 1.02 := fun s t h hst => B1b hd hst (E1_near he h)
  have g3 : ∀ s t, far s t → s ≠ t → b1 d s t ≤ 0.01 := fun s t h hst => B1b hd hst (E1_far he h)
  have g01 : b1 d 0 1 ≤ 2.1 * d := B1b' hd (by decide) (E1_01 he)
  have g10 : b1 d 1 0 ≤ 2.1 * d := B1b' hd (by decide) (E1_10 he)
  have dg0 : ∀ s : Fin 6, 2 ≤ s → b0 d s s = 1 := fun s h => by rw [b0_diag, if_neg (not_lt.mpr h)]
  have dg1 : ∀ s : Fin 6, 2 ≤ s → b1 d s s = 1 := fun s h => by rw [b1_diag, if_neg (not_lt.mpr h)]
  have eK : ∀ k : ℝ, k / d = k * d⁻¹ := fun k => by ring
  refine ⟨fun s t => Finset.sum_nonneg fun r _ => mul_nonneg (by split_ifs <;> positivity) (abs_nonneg _),
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    cases z
    · simp only [BB_f, Bool.false_eq_true, if_false, eK]
      have ht' : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by revert ht; revert t; decide
      rcases ht' with rfl | rfl | rfl | rfl
      · linarith [dg0 2 (by decide), f2 3 2 (by simp [near]) (by decide), f3 4 2 (by simp [far]) (by decide), f3 5 2 (by simp [far]) (by decide)]
      · linarith [dg0 3 (by decide), f2 2 3 (by simp [near]) (by decide), f3 4 3 (by simp [far]) (by decide), f3 5 3 (by simp [far]) (by decide)]
      · linarith [dg0 4 (by decide), f2 5 4 (by simp [near]) (by decide), f3 2 4 (by simp [far]) (by decide), f3 3 4 (by simp [far]) (by decide)]
      · linarith [dg0 5 (by decide), f2 4 5 (by simp [near]) (by decide), f3 2 5 (by simp [far]) (by decide), f3 3 5 (by simp [far]) (by decide)]
    · simp only [BB_t, if_true]
      have ht' : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by revert ht; revert t; decide
      rcases ht' with rfl | rfl | rfl | rfl
      · linarith [dg1 2 (by decide), g2 3 2 (by simp [near]) (by decide), g3 4 2 (by simp [far]) (by decide), g3 5 2 (by simp [far]) (by decide)]
      · linarith [dg1 3 (by decide), g2 2 3 (by simp [near]) (by decide), g3 4 3 (by simp [far]) (by decide), g3 5 3 (by simp [far]) (by decide)]
      · linarith [dg1 4 (by decide), g2 5 4 (by simp [near]) (by decide), g3 2 4 (by simp [far]) (by decide), g3 3 4 (by simp [far]) (by decide)]
      · linarith [dg1 5 (by decide), g2 4 5 (by simp [near]) (by decide), g3 2 5 (by simp [far]) (by decide), g3 3 5 (by simp [far]) (by decide)]
  · intro t ht
    have ht' : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by revert ht; revert t; decide
    cases z
    · simp only [BB_f, Bool.false_eq_true, if_false, eK]
      rcases ht' with rfl | rfl | rfl | rfl
      · linarith [f0 0 2 (by simp [big]) (by decide), f1 1 2 (by simp [tiny]) (by decide)]
      · linarith [f0 0 3 (by simp [big]) (by decide), f1 1 3 (by simp [tiny]) (by decide)]
      · linarith [f0 1 4 (by simp [big]) (by decide), f1 0 4 (by simp [tiny]) (by decide)]
      · linarith [f0 1 5 (by simp [big]) (by decide), f1 0 5 (by simp [tiny]) (by decide)]
    · simp only [BB_t, if_true]
      rcases ht' with rfl | rfl | rfl | rfl
      · linarith [g0 0 2 (by simp [big]) (by decide), g1 1 2 (by simp [tiny]) (by decide)]
      · linarith [g0 0 3 (by simp [big]) (by decide), g1 1 3 (by simp [tiny]) (by decide)]
      · linarith [g0 1 4 (by simp [big]) (by decide), g1 0 4 (by simp [tiny]) (by decide)]
      · linarith [g0 1 5 (by simp [big]) (by decide), g1 0 5 (by simp [tiny]) (by decide)]
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by revert ht; revert t; decide
    cases z
    · simp only [BB_f, Bool.false_eq_true, if_false, eK]
      rcases ht' with rfl | rfl
      · linarith [f0 2 0 (by simp [big]) (by decide), f0 3 0 (by simp [big]) (by decide), f1 4 0 (by simp [tiny]) (by decide), f1 5 0 (by simp [tiny]) (by decide)]
      · linarith [f0 4 1 (by simp [big]) (by decide), f0 5 1 (by simp [big]) (by decide), f1 2 1 (by simp [tiny]) (by decide), f1 3 1 (by simp [tiny]) (by decide)]
    · simp only [BB_t, if_true]
      rcases ht' with rfl | rfl
      · linarith [g0 2 0 (by simp [big]) (by decide), g0 3 0 (by simp [big]) (by decide), g1 4 0 (by simp [tiny]) (by decide), g1 5 0 (by simp [tiny]) (by decide)]
      · linarith [g0 4 1 (by simp [big]) (by decide), g0 5 1 (by simp [big]) (by decide), g1 2 1 (by simp [tiny]) (by decide), g1 3 1 (by simp [tiny]) (by decide)]
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by revert ht; revert t; decide
    have q0 : b0 d 0 0 = 0 := by rw [b0_diag]; simp
    have q1 : b0 d 1 1 = 0 := by rw [b0_diag]; simp
    have r0 : b1 d 0 0 = d ^ 2 := by rw [b1_diag]; simp
    have r1 : b1 d 1 1 = d ^ 2 := by rw [b1_diag]; simp
    cases z
    · simp only [BB_f, Bool.false_eq_true, if_false]
      rcases ht' with rfl | rfl
      · linarith
      · linarith
    · simp only [BB_t, if_true]
      rcases ht' with rfl | rfl <;> nlinarith

/-! exchanging the two copies -/
def sw : Fin 6 → Fin 6 := ![0, 2, 1, 3, 4, 5]
lemma sw_sw (s : Fin 6) : sw (sw s) = s := by revert s; decide
lemma tc_sw (d : ℝ) (s t r : Fin 6) : tc d (sw s) (sw t) (sw r) = tc d s t r := by
  have hc : ∀ s, ec (sw s) = ec s := by decide
  have ha : ∀ s, ea (sw s) = eb s := by decide
  have hb : ∀ s, eb (sw s) = ea s := by decide
  have hg : ∀ s, eg (sw s) = eg s := by decide
  have hs : ∀ s, es (sw s) = es s := by decide
  have ht : ∀ s, et (sw s) = et s := by decide
  have inj : ∀ s t, sw s = sw t ↔ s = t := by decide
  unfold tc
  simp only [inj, W0, Wp, Wq, Wd, Wc, Wa, hc, ha, hb, hg, hs, ht]
  split_ifs with h
  · rfl
  · rfl
  · have e : ∀ v0 vp vq vd vc va : ℝ, tt (d ^ 2) v0 vq vp vd vc va (sw r) = tt (d ^ 2) v0 vp vq vd vc va r := by
      intro v0 vp vq vd vc va
      fin_cases r <;> simp [sw, tt]; ring
    rw [← e]
    congr 1; ring
end TL

end part_T7b

section part_T8b

namespace TL

lemma Md.run {d K : ℝ} (hd : 1000 ≤ d) (hK : 0 ≤ K) (m : ℕ) {z : ℕ → Bool}
    {B : ℕ → Fin 6 → Fin 6 → ℝ} (hB : ∀ t, RB d K (z t) (B t)) {c : ℝ} (hc : 0 ≤ c)
    {y : Fin 6 → ℝ} {n : Fin 2 → ℝ} (h : Md d c y n) :
    Md d (c * (1 + (K + 1) / d) ^ m) (run B y m) (run (fun t => A2 d (z t)) n m) := by
  have hd0 : 0 < d := by linarith
  induction m with
  | zero => simpa [TL.run] using h
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hd hK (by positivity) (hB m)

lemma Md.e1 {d c : ℝ} (hc : 0 ≤ c) {y : Fin 6 → ℝ} {n : Fin 2 → ℝ} (h : Md d c y n)
    (s : Fin 6) (hs : 2 ≤ s) : y s ≤ c * n 0 ^ 2 := by
  obtain ⟨v, hv, ⟨hy, hn⟩ | ⟨hy, hn⟩ | ⟨hy, hn⟩⟩ := h
  · exact (hy.2.1 s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hn.1 2) hc)
  all_goals
    refine (hy.2.1 s hs).trans ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.1 2) hc
    nlinarith [mul_nonneg hc (sq_nonneg v)]

lemma Md.e2 {d c : ℝ} (hd : 1000 ≤ d) (hc : 0 ≤ c) {y : Fin 6 → ℝ} {n : Fin 2 → ℝ} (h : Md d c y n)
    (s : Fin 6) (hs : s < 2) : y s ≤ c * d * n 0 ^ 2 := by
  have hd0 : 0 < d := by linarith
  have h1d : 1 / d ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hd
  obtain ⟨v, hv, ⟨hy, hn⟩ | ⟨hy, hn⟩ | ⟨hy, hn⟩⟩ := h
  · exact (hy.2.2 s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hn.1 2) (by positivity))
  all_goals
    refine (hy.2.2 s hs).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.1 2)
      (show 0 ≤ c * d by positivity)
    refine le_trans ?_ h1
    have hcv : 0 ≤ c * v ^ 2 := by positivity
    rw [div_eq_mul_one_div]
    nlinarith [mul_le_mul_of_nonneg_left h1d hcv, mul_le_mul_of_nonneg_left hd hcv]

lemma Md.e3 {d c : ℝ} (hd : 1000 ≤ d) (hc : 0 ≤ c) {y : Fin 6 → ℝ} {n : Fin 2 → ℝ} (h : Md d c y n)
    (s : Fin 6) (hs : s < 2) : y s ≤ 3 * (c * d) * n 1 ^ 2 := by
  have hd0 : 0 < d := by linarith
  obtain ⟨v, hv, ⟨hy, hn⟩ | ⟨hy, hn⟩ | ⟨hy, hn⟩⟩ := h
  · refine (hy.2.2 s hs).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.2 2)
      (show 0 ≤ 3 * (c * d) by positivity)
    refine le_trans ?_ h1
    have : 3 * (c * d) * (d * v) ^ 2 = (c * d * v ^ 2) * (3 * d ^ 2) := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  all_goals
    refine (hy.2.2 s hs).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.2 2)
      (show 0 ≤ 3 * (c * d) by positivity)
    refine le_trans ?_ h1
    have e : ∀ k : ℝ, 3 * (c * d) * (k * v / d) ^ 2 = 3 * k ^ 2 * (c * v ^ 2 / d) := by
      intro k; field_simp
    rw [e]
    have : 0 ≤ c * v ^ 2 / d := by positivity
    have e2 : ∀ k : ℝ, k * c * v ^ 2 / d = k * (c * v ^ 2 / d) := by intro k; ring
    rw [e2]
    nlinarith

lemma run_nonneg {S : Type} [Fintype S] {B : ℕ → S → S → ℝ} (hB : ∀ t s s', 0 ≤ B t s s')
    {y : S → ℝ} (hy : ∀ s, 0 ≤ y s) (m : ℕ) (s : S) : 0 ≤ run B y m s := by
  induction m generalizing s with
  | zero => exact hy s
  | succ m ih => exact Finset.sum_nonneg fun r _ => mul_nonneg (ih r) (hB m r s)

lemma A2_nonneg {d : ℝ} (hd : 0 ≤ d) (z : Bool) (s s' : Fin 2) : 0 ≤ A2 d z s s' := by
  unfold A2; split_ifs <;> positivity

theorem transfer {d K : ℝ} (hd : 1000 ≤ d) (hK : 0 ≤ K) (m : ℕ) {z : ℕ → Bool}
    {B : ℕ → Fin 6 → Fin 6 → ℝ} (hB : ∀ t, RB d K (z t) (B t)) :
    ∑ s0, run B (fun s => if s = s0 then 1 else 0) (m + 1) s0 ≤
      72 * (1 + (K + 1) / d) ^ (m + 1) *
        (∑ s0, run (fun t => A2 d (z t)) (fun s => if s = s0 then 1 else 0) (m + 1) s0) ^ 2 := by
  have hd0 : 0 < d := by linarith
  set r := 1 + (K + 1) / d with hr
  have hr1 : 1 + K / d ≤ r := by rw [hr, add_div]; have : 0 < 1 / d := by positivity
                                 linarith
  have hKd : 0 ≤ K / d := by positivity
  have hr0 : 1 ≤ r := by linarith
  set N : Fin 2 → ℝ := fun s0 => run (fun t => A2 d (z t)) (fun s => if s = s0 then 1 else 0) (m + 1) s0 with hN
  have hNn : ∀ s, 0 ≤ N s := fun s => run_nonneg (fun t => A2_nonneg hd0.le _)
    (fun s => by split_ifs <;> norm_num) _ _
  have hS : ∑ s0, N s0 = N 0 + N 1 := Fin.sum_univ_two _
  have h0 : N 0 ^ 2 ≤ (∑ s0, N s0) ^ 2 := pow_le_pow_left₀ (hNn 0) (by rw [hS]; linarith [hNn 1]) 2
  have h1 : N 1 ^ 2 ≤ (∑ s0, N s0) ^ 2 := pow_le_pow_left₀ (hNn 1) (by rw [hS]; linarith [hNn 0]) 2
  have hB' : ∀ t, RB d K (z (t + 1)) (B (t + 1)) := fun t => hB _
  have hrm : 0 ≤ r ^ (m + 1) := by positivity
  have hn0 : Nb (fun s : Fin 2 => if s = 0 then (1 : ℝ) else 0) 1 0 := by constructor <;> simp
  have hn1 : Nb (fun s : Fin 2 => if s = 1 then (1 : ℝ) else 0) 0 1 := by constructor <;> simp
  have key : ∀ s0, run B (fun s => if s = s0 then 1 else 0) (m + 1) s0 ≤
      12 * r ^ (m + 1) * (∑ s0, N s0) ^ 2 := by
    intro s0
    by_cases hs : 2 ≤ s0
    · have hy : Yb (fun s => if s = s0 then (1 : ℝ) else 0) 1 0 := by
        refine ⟨fun s => by dsimp only; split_ifs <;> norm_num, fun s _ => by dsimp only; split_ifs <;> norm_num, fun s h => ?_⟩
        dsimp only; rw [if_neg]; rintro rfl; exact absurd hs (not_le.mpr h)
      have hM : Md d (4 * r) (fun s' => ∑ s, (if s = s0 then (1 : ℝ) else 0) * B 0 s s')
          (fun s' => ∑ s, (if s = 0 then (1 : ℝ) else 0) * A2 d (z 0) s s') := by
        have hy' := hy.step (hB 0)
        cases hz : z 0 with
        | false =>
          rw [hz] at hy'
          refine ⟨1 / 2, by norm_num, Or.inr (Or.inr ⟨hy'.mono ?_ ?_, (hn0.stepF hd (by norm_num) le_rfl).mono ?_ ?_⟩)⟩
          · simp; nlinarith
          · simp only [Bool.false_eq_true, if_false, one_mul, zero_mul, add_zero]
            rw [div_le_div_iff_of_pos_right hd0]; nlinarith
          · norm_num
          · rw [mul_one, div_le_div_iff_of_pos_right hd0]; norm_num
        | true =>
          rw [hz] at hy'
          refine ⟨1, one_pos, Or.inl ⟨hy'.mono ?_ ?_, (hn0.stepT hd0.le).mono ?_ ?_⟩⟩
          · simp; nlinarith
          · simp; nlinarith
          · simp
          · simp
      have := (hM.run hd hK m hB' (by positivity)).e1 (by positivity) s0 hs
      rw [← run_front B, ← run_front (fun t => A2 d (z t))] at this
      refine this.trans ?_
      have e : 4 * r * r ^ m = 4 * r ^ (m + 1) := by ring
      rw [← hr, e]
      change 4 * r ^ (m + 1) * N 0 ^ 2 ≤ _
      nlinarith [mul_le_mul_of_nonneg_left h0 hrm, mul_nonneg hrm (sq_nonneg (∑ s0, N s0))]
    · have hs' : s0 < 2 := not_le.mp hs
      have hy : Yb (fun s => if s = s0 then (1 : ℝ) else 0) 0 1 := by
        refine ⟨fun s => by dsimp only; split_ifs <;> norm_num, fun s h => ?_, fun s _ => by dsimp only; split_ifs <;> norm_num⟩
        dsimp only; rw [if_neg]; rintro rfl; exact hs h
      have hy' := hy.step (hB 0)
      cases hz : z 0 with
      | false =>
        rw [hz] at hy'
        have hM : Md d (4 * r / d) (fun s' => ∑ s, (if s = s0 then (1 : ℝ) else 0) * B 0 s s')
            (fun s' => ∑ s, (if s = 0 then (1 : ℝ) else 0) * A2 d (z 0) s s') := by
          rw [hz]
          refine ⟨1 / 2, by norm_num, Or.inr (Or.inr ⟨hy'.mono ?_ ?_, (hn0.stepF hd (by norm_num) le_rfl).mono ?_ ?_⟩)⟩
          · simp only [Bool.false_eq_true, if_false, one_mul, zero_mul, zero_add]
            rw [show 2.1 * (4 * r / d) * (1 / 2) ^ 2 = 2.1 * r / d by ring, div_le_div_iff_of_pos_right hd0]
            nlinarith
          · simp; positivity
          · norm_num
          · rw [mul_one, div_le_div_iff_of_pos_right hd0]; norm_num
        have := (hM.run hd hK m hB' (by positivity)).e2 hd (by positivity) s0 hs'
        rw [← run_front B, ← run_front (fun t => A2 d (z t))] at this
        refine this.trans ?_
        have e : 4 * r / d * r ^ m * d = 4 * r ^ (m + 1) := by field_simp; ring
        rw [← hr, e]
        change 4 * r ^ (m + 1) * N 0 ^ 2 ≤ _
        nlinarith [mul_le_mul_of_nonneg_left h0 hrm, mul_nonneg hrm (sq_nonneg (∑ s0, N s0))]
      | true =>
        rw [hz] at hy'
        have hM : Md d (4 * r / d) (fun s' => ∑ s, (if s = s0 then (1 : ℝ) else 0) * B 0 s s')
            (fun s' => ∑ s, (if s = 1 then (1 : ℝ) else 0) * A2 d (z 0) s s') := by
          rw [hz]
          refine ⟨d, hd0, Or.inl ⟨hy'.mono ?_ ?_, (hn1.stepT hd0.le).mono ?_ ?_⟩⟩
          · simp only [if_true, one_mul, zero_mul, zero_add]
            rw [show 4 * r / d * d ^ 2 = 4 * r * d by field_simp]; nlinarith
          · simp only [if_true, one_mul, zero_mul, zero_add]
            rw [show 4 * r / d * d * d ^ 2 = 4 * r * d ^ 2 by field_simp]; nlinarith [sq_nonneg d]
          · simp
          · simp
        have := (hM.run hd hK m hB' (by positivity)).e3 hd (by positivity) s0 hs'
        rw [← run_front B, ← run_front (fun t => A2 d (z t))] at this
        refine this.trans ?_
        have e : 3 * (4 * r / d * r ^ m * d) = 12 * r ^ (m + 1) := by field_simp; ring
        rw [← hr, e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc _ ≤ ∑ _s0 : Fin 6, 12 * r ^ (m + 1) * (∑ s0, N s0) ^ 2 := Finset.sum_le_sum fun s _ => key s
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
end TL

end part_T8b

end

section

section part_T9

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open ShadowBootstrap
open scoped Kronecker

namespace TL

section embed
variable {r n : ℕ} (e : Fin r ↪ Fin n)

/-- splitting of the register along the range of `e` -/
noncomputable def eB : Bits n ≃ (({i // i ∈ Set.range e}) → Fin 2) × (({i // i ∉ Set.range e}) → Fin 2) := by
  classical
  exact Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => Fin 2)
noncomputable def eP : Bits r ≃ (({i // i ∈ Set.range e}) → Fin 2) :=
  Equiv.arrowCongr (Equiv.ofInjective e e.injective) (Equiv.refl (Fin 2))

noncomputable def TP (A : Op r) (B : Matrix (({i // i ∉ Set.range e}) → Fin 2) (({i // i ∉ Set.range e}) → Fin 2) ℂ) :
    Op n := by
  classical
  exact ((A.submatrix (eP e).symm (eP e).symm) ⊗ₖ B).submatrix (eB e) (eB e)

lemma TP_apply (A : Op r) (B : Matrix (({i // i ∉ Set.range e}) → Fin 2) (({i // i ∉ Set.range e}) → Fin 2) ℂ)
    (a b : Bits n) : TP e A B a b = A (a ∘ e) (b ∘ e) * B (fun x => a x.1) (fun x => b x.1) := rfl

lemma embed_TP (G : Matrix.unitaryGroup (Bits r) ℂ) : (embedGate e G : Op n) = TP e (G : Op r) 1 := by
  ext a b
  rw [TP_apply, Matrix.one_apply]
  change (G : Op r) (a ∘ e) (b ∘ e) * (1 : Matrix _ _ ℂ) _ _ = _
  rw [Matrix.one_apply]
  rfl

lemma TP_mul (A A' : Op r) (B B' : Matrix (({i // i ∉ Set.range e}) → Fin 2) (({i // i ∉ Set.range e}) → Fin 2) ℂ) :
    TP e A B * TP e A' B' = TP e (A * A') (B * B') := by
  classical
  simp only [TP, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma TP_star (A : Op r) (B : Matrix (({i // i ∉ Set.range e}) → Fin 2) (({i // i ∉ Set.range e}) → Fin 2) ℂ) :
    star (TP e A B) = TP e (star A) (star B) := by
  ext p q; simp [TP_apply, Matrix.star_apply]

lemma prod_rng (f : Fin n → ℂ) (s : Finset {i // i ∈ Set.range e}) (hs : ∀ x, x ∈ s) :
    ∏ x ∈ s, f x.1 = ∏ i, f (e i) := by
  symm
  refine Finset.prod_bij (fun i _ => ⟨e i, Set.mem_range_self i⟩) (fun _ _ => hs _)
    (fun i _ j _ h => e.injective (congrArg Subtype.val h)) ?_ (fun _ _ => rfl)
  rintro ⟨x, i, rfl⟩ _
  exact ⟨i, Finset.mem_univ _, rfl⟩

lemma pv_TP (l : PV n) : pv l = TP e (pv (l ∘ e)) (Matrix.of fun a b => ∏ x : {i // i ∉ Set.range e},
    p1 (l x.1) (a x) (b x)) := by
  classical
  ext a b
  rw [TP_apply]
  simp only [pv, Matrix.of_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x => x ∈ Set.range e)]
  congr 1
  refine prod_rng e (fun i => p1 (l i) (a i) (b i)) _ (fun x => ?_)
  first
    | exact @Finset.mem_univ _ _ x
    | simp

lemma embed_acts {G : Matrix.unitaryGroup (Bits r) ℂ} {g : PV r → PV r} (hg : Acts G g)
    (l m : PV n) (h1 : ∀ i, m (e i) = g (l ∘ e) i) (h2 : ∀ x, x ∉ Set.range e → m x = l x) :
    ∃ c : ℂ, c * c = 1 ∧ (embedGate e G : Op n) * pv l * star (embedGate e G : Op n) = c • pv m := by
  obtain ⟨c, hc, h⟩ := hg (l ∘ e)
  refine ⟨c, hc, ?_⟩
  rw [embed_TP, pv_TP e l, TP_star, TP_mul, TP_mul, h, star_one, mul_one, one_mul, pv_TP e m]
  have e1 : m ∘ e = g (l ∘ e) := funext h1
  rw [e1]
  ext a b
  rw [Matrix.smul_apply, TP_apply, TP_apply, Matrix.smul_apply, smul_mul_assoc]
  congr 2
  simp only [Matrix.of_apply]
  exact Finset.prod_congr rfl fun x _ => by rw [h2 x.1 x.2]
end embed

section layer
variable {k m : ℕ}

lemma list_acts (e : Fin m → (Fin k ↪ Fin (k * m))) (he : ∀ j j', j ≠ j' → ∀ i i', e j i ≠ e j' i')
    (c : Fin m → CliffordLabel k) (L : List (Fin m)) (hL : L.Nodup) (l μ : PV (k * m))
    (h1 : ∀ j ∈ L, ∀ i, μ (e j i) = aL (c j) (l ∘ e j) i)
    (h2 : ∀ x, (∀ j ∈ L, ∀ i, x ≠ e j i) → μ x = l x) :
    ∃ a : ℂ, a * a = 1 ∧ ((L.map fun j => embedGate (e j) (c j).rep).prod : Op (k * m)) * pv l *
      star ((L.map fun j => embedGate (e j) (c j).rep).prod : Op (k * m)) = a • pv μ := by
  classical
  induction L generalizing μ with
  | nil =>
    have : μ = l := funext fun x => h2 x (by simp)
    exact ⟨1, by norm_num, by simp [this]⟩
  | cons j L ih =>
    have hj := (List.nodup_cons.mp hL).1
    set ν : PV (k * m) := fun x => if x ∈ Set.range (e j) then l x else μ x with hν
    obtain ⟨a, ha, h3⟩ := ih (List.nodup_cons.mp hL).2 ν
      (by
        intro j' hj' i
        have hne : j ≠ j' := by rintro rfl; exact hj hj'
        have : e j' i ∉ Set.range (e j) := by rintro ⟨i', h⟩; exact he j j' hne i' i h
        rw [hν]; simp only [if_neg this]
        exact h1 j' (List.mem_cons_of_mem _ hj') i)
      (by
        intro x hx
        by_cases hxj : x ∈ Set.range (e j)
        · simp only [hν, if_pos hxj]
        · simp only [hν, if_neg hxj]
          refine h2 x fun j' hj' i => ?_
          rcases List.mem_cons.mp hj' with rfl | h
          · rintro rfl; exact hxj ⟨i, rfl⟩
          · exact hx j' h i)
    obtain ⟨b, hb, h4⟩ := embed_acts (e j) (aL_spec (c j)) ν μ
      (by
        intro i
        have : ν ∘ e j = l ∘ e j := by
          funext i; simp only [hν, Function.comp_apply, if_pos (Set.mem_range_self i)]
        rw [this]; exact h1 j List.mem_cons_self i)
      (by intro x hx; simp only [hν, if_neg hx])
    refine ⟨a * b, by linear_combination b * b * ha + hb, ?_⟩
    rw [List.map_cons, List.prod_cons]
    have ec : ((embedGate (e j) (c j).rep * (L.map fun j => embedGate (e j) (c j).rep).prod :
      Matrix.unitaryGroup (Bits (k * m)) ℂ) : Op (k * m)) = (embedGate (e j) (c j).rep : Op (k * m)) *
      ((L.map fun j => embedGate (e j) (c j).rep).prod : Matrix.unitaryGroup (Bits (k * m)) ℂ) := rfl
    rw [ec, star_mul, mul_smul, ← h4, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h3]
    simp only [mul_assoc]

/-- the coordinates of the first layer -/
lemma emb1_inj : Function.Injective (fun p : Fin m × Fin k => blockEmb1 k m p.1 p.2) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  have h1 : j.1 * k + i.1 = j'.1 * k + i'.1 := congrArg Fin.val h
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
  have h2 : j.1 = j'.1 := by
    have a := congrArg (· / k) h1
    simp only [mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt i.2, Nat.div_eq_of_lt i'.2, add_zero] at a
    exact a
  have h3 : i.1 = i'.1 := by rw [h2] at h1; omega
  exact Prod.ext (Fin.ext h2) (Fin.ext h3)

noncomputable def Eq1 (k m : ℕ) : Fin m × Fin k ≃ Fin (k * m) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨emb1_inj, by simp [mul_comm]⟩)
noncomputable def Eq2 (k m : ℕ) : Fin m × Fin k ≃ Fin (k * m) := (Eq1 k m).trans ((finRotate (k * m)) ^ (k / 2))

lemma Eq1_apply (j : Fin m) (i : Fin k) : Eq1 k m (j, i) = blockEmb1 k m j i := rfl
lemma Eq2_apply (j : Fin m) (i : Fin k) : Eq2 k m (j, i) = blockEmb2 k m j i := rfl

/-- the action of a layer placed by `E` -/
noncomputable def LA (E : Fin m × Fin k ≃ Fin (k * m)) (c : Fin m → CliffordLabel k) (l : PV (k * m)) :
    PV (k * m) :=
  fun x => aL (c (E.symm x).1) (fun i => l (E ((E.symm x).1, i))) (E.symm x).2

lemma LA_apply (E : Fin m × Fin k ≃ Fin (k * m)) (c : Fin m → CliffordLabel k) (l : PV (k * m))
    (j : Fin m) : (fun i => LA E c l (E (j, i))) = aL (c j) (fun i => l (E (j, i))) := by
  funext i; simp only [LA, Equiv.symm_apply_apply]

lemma LA_zero (E : Fin m × Fin k ≃ Fin (k * m)) (c : Fin m → CliffordLabel k) :
    LA E c 0 = 0 := by
  funext x
  have : aL (c (E.symm x).1) (fun i => (0 : PV (k * m)) (E ((E.symm x).1, i))) = 0 := (aL_spec _).zero
  exact congrFun this _

lemma layer_acts (E : Fin m × Fin k ≃ Fin (k * m)) (e : Fin m → (Fin k ↪ Fin (k * m)))
    (hE : ∀ j i, E (j, i) = e j i) (c : Fin m → CliffordLabel k) : Acts (blockLayer e c) (LA E c) := by
  intro l
  have := list_acts e (fun j j' hj i i' h => by
      rw [← hE, ← hE] at h; exact hj (congrArg Prod.fst (E.injective h))) c (List.finRange m)
    (List.nodup_finRange m) l (LA E c l)
    (fun j _ i => by
      rw [← hE]
      have h := congrFun (LA_apply E c l j) i
      simp only [hE] at h ⊢; exact h)
    (fun x hx => absurd (hE _ _ ▸ (E.apply_symm_apply x).symm) (hx (E.symm x).1 (List.mem_finRange _) (E.symm x).2))
  rw [blockLayer, List.ofFn_eq_map]
  exact this

variable [Fintype (CliffordLabel k)]
/-- the action of a two-layer circuit -/
noncomputable def L2 (c : (Fin m → CliffordLabel k) × (Fin m → CliffordLabel k)) (l : PV (k * m)) :
    PV (k * m) := LA (Eq2 k m) c.2 (LA (Eq1 k m) c.1 l)

lemma L2_acts (c : (Fin m → CliffordLabel k) × (Fin m → CliffordLabel k)) :
    Acts ((twoLayer k m).U c) (L2 c) :=
  (layer_acts (Eq2 k m) (blockEmb2 k m) Eq2_apply c.2).mul (layer_acts (Eq1 k m) (blockEmb1 k m) Eq1_apply c.1)
end layer

section phi
variable {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)

lemma zt_diag (μ : PV n) : Matrix.diagonal (fun b => (pv μ : Op n) b b) = (zt μ : ℂ) • pv μ := by
  by_cases h : ∀ i, (μ i).1 = 0
  · have hz : zt μ = 1 := Finset.prod_eq_one fun i _ => if_pos (h i)
    rw [hz, Complex.ofReal_one, one_smul]
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      symm
      simp only [pv, Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [p1, h j, hj]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hz : zt μ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hz, Complex.ofReal_zero, zero_smul]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, pv, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [p1, hj]
    · simp [Matrix.diagonal_apply_ne _ hab]

lemma Phi_pv {i : ι} {f : PV n → PV n} (hf : Acts (E.U i) f) (l : PV n) :
    Phi E i (pv l) = (zt (f l) : ℂ) • pv l := by
  obtain ⟨c, hc, h⟩ := hf l
  have h' : E.mat i * pv l * star (E.mat i) = c • pv (f l) := h
  have hd : Matrix.diagonal (diagEntry E i (pv l)) = (zt (f l) : ℂ) • (E.mat i * pv l * star (E.mat i)) := by
    have e : diagEntry E i (pv l) = fun b => (E.mat i * pv l * star (E.mat i)) b b := rfl
    rw [e, h', smul_comm, ← zt_diag]
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.diagonal_apply_ne _ hab]
  rw [Phi_diag, hd, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc _ = (star (E.mat i) * E.mat i) * pv l * (star (E.mat i) * E.mat i) := by
        simp only [mul_assoc]
    _ = _ := by rw [star_mul_U, one_mul, mul_one]
end phi
end TL

end part_T9

section part_T10

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open ShadowBootstrap

namespace TL

/-- average of a product over independent uniform labels -/
lemma avg_prod {L : Type} [Fintype L] {m : ℕ} (f : Fin m → L → ℝ) :
    (1 / (Fintype.card (Fin m → L) : ℝ)) * ∑ c : Fin m → L, ∏ j, f j (c j) =
      ∏ j, ((1 / (Fintype.card L : ℝ)) * ∑ c, f j c) := by
  have h := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset L)) f).symm
  rw [Fintype.piFinset_univ] at h
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast; rw [one_div_pow]

lemma sum_prod {S : Type} [Fintype S] {m : ℕ} (f : Fin m → S → ℝ) :
    ∏ j, ∑ s, f j s = ∑ w : Fin m → S, ∏ j, f j (w j) := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset S)) f
  rwa [Fintype.piFinset_univ] at h

section
variable {h m : ℕ}

/-- first-layer blocks of a label -/
noncomputable def bk (l : PV ((h + h) * m)) (j : Fin m) : PV (h + h) := fun i => l (Eq1 (h + h) m (j, i))
noncomputable def bk2 (l : PV ((h + h) * m)) (j : Fin m) : PV (h + h) := fun i => l (Eq2 (h + h) m (j, i))

lemma rot_pow (N : ℕ) (a : ℕ) (x : Fin N) : (((finRotate N) ^ a) x).1 = (x.1 + a) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    cases N with
    | zero => exact x.elim0
    | succ N =>
      have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 % (N + 1) := rfl
      rw [finRotate_succ_apply, Fin.val_add, ih, h1, ← Nat.add_mod, add_assoc]

lemma blk_a (j : Fin m) (i : Fin h) :
    Eq2 (h + h) m (j, Fin.castAdd h i) = Eq1 (h + h) m (j, Fin.natAdd h i) := by
  apply Fin.ext
  rw [Eq2_apply, Eq1_apply]
  change (((finRotate ((h + h) * m)) ^ ((h + h) / 2)) (blockEmb1 (h + h) m j (Fin.castAdd h i))).1 = _
  rw [rot_pow]
  have h2 : (h + h) / 2 = h := by omega
  rw [h2]
  have e1 : (blockEmb1 (h + h) m j (Fin.castAdd h i)).1 = j.1 * (h + h) + i.1 := rfl
  have e2 : (blockEmb1 (h + h) m j (Fin.natAdd h i)).1 = j.1 * (h + h) + (h + i.1) := rfl
  rw [e1, e2, Nat.mod_eq_of_lt]
  · ring
  · have := (blockEmb1 (h + h) m j (Fin.natAdd h i)).2
    rw [e2] at this; omega

lemma blk_b (j : Fin m) (i : Fin h) :
    Eq2 (h + h) m (j, Fin.natAdd h i) = Eq1 (h + h) m (finRotate m j, Fin.castAdd h i) := by
  apply Fin.ext
  rw [Eq2_apply, Eq1_apply]
  change (((finRotate ((h + h) * m)) ^ ((h + h) / 2)) (blockEmb1 (h + h) m j (Fin.natAdd h i))).1 = _
  rw [rot_pow]
  have h2 : (h + h) / 2 = h := by omega
  rw [h2]
  have e1 : (blockEmb1 (h + h) m (finRotate m j) (Fin.castAdd h i)).1 = (finRotate m j).1 * (h + h) + i.1 := rfl
  have e2 : (blockEmb1 (h + h) m j (Fin.natAdd h i)).1 = j.1 * (h + h) + (h + i.1) := rfl
  have e3 : (finRotate m j).1 = (j.1 + 1) % m := by simpa using rot_pow m 1 j
  rw [e1, e2, e3]
  have hj := j.2
  have hi := i.2
  by_cases hm : j.1 + 1 = m
  · have : j.1 * (h + h) + (h + i.1) + h = i.1 + (h + h) * (j.1 + 1) := by ring
    rw [hm] at this
    rw [this, hm, Nat.mod_self, zero_mul, zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt]
    have h5 : 1 ≤ m := by omega
    have h6 := Nat.mul_le_mul_left (h + h) h5
    omega
  · have hlt : j.1 + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt]
    · ring
    · have : (j.1 + 2) * (h + h) ≤ m * (h + h) := Nat.mul_le_mul_right _ (by omega)
      nlinarith

lemma prod_blk {M : Type} [CommMonoid M] (E : Fin m × Fin (h + h) ≃ Fin ((h + h) * m))
    (f : Fin ((h + h) * m) → M) : ∏ x, f x = ∏ j, ∏ i, f (E (j, i)) := by
  rw [← E.prod_comp, Fintype.prod_prod_type]

lemma zt_blk (l : PV ((h + h) * m)) : zt l = ∏ j, zt (bk2 l j) := prod_blk (Eq2 (h + h) m) _

/-- regrouping of the half-block characters -/
lemma regroup (π : Fin m → Fin 6) (l l' : PV ((h + h) * m)) :
    ∏ j, chi (π j) (bk2 l j) (bk2 l' j) =
      ∏ j, FF (π ((finRotate m).symm j)) (π j) (bk l j) (bk l' j) := by
  have h1 : ∀ j, chi (π j) (bk2 l j) (bk2 l' j) = chi (π j) (Rp (bk l j)) (Rp (bk l' j)) *
      chi (π j) (Lp (bk l (finRotate m j))) (Lp (bk l' (finRotate m j))) := by
    intro j
    rw [chi, Fin.prod_univ_add]
    simp only [bk2, blk_a, blk_b]; rfl
  simp only [h1, FF, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  exact Fintype.prod_equiv (finRotate m) _ _ fun j => by rw [Equiv.symm_apply_apply]

variable [Fintype (CliffordLabel (h + h))]

/-- pair correlation of the visible labels -/
noncomputable def tau (l l' : PV ((h + h) * m)) : ℝ :=
  ∑ c, (twoLayer (h + h) m).w.prob c * (zt (L2 c l) * zt (L2 c l'))

lemma tau_avg (l l' : PV ((h + h) * m)) : tau l l' =
    (1 / (Fintype.card (Fin m → CliffordLabel (h + h)) : ℝ)) * ∑ c1 : Fin m → CliffordLabel (h + h),
      ∏ j, MF (fun p q => zt p * zt q) (bk2 (LA (Eq1 (h + h) m) c1 l) j) (bk2 (LA (Eq1 (h + h) m) c1 l') j) := by
  have hp : ∀ c, (twoLayer (h + h) m).w.prob c =
      1 / (Fintype.card (Fin m → CliffordLabel (h + h)) : ℝ) *
        (1 / (Fintype.card (Fin m → CliffordLabel (h + h)) : ℝ)) := by
    intro c
    have : (twoLayer (h + h) m).w.prob c =
      1 / ((Fintype.card ((Fin m → CliffordLabel (h + h)) × (Fin m → CliffordLabel (h + h))) : ℕ) : ℝ) := rfl
    rw [this, Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  simp only [tau, hp]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  simp only [MF]
  rw [← avg_prod (fun j c => zt (aL c (bk2 (LA (Eq1 (h + h) m) c1 l) j)) *
    zt (aL c (bk2 (LA (Eq1 (h + h) m) c1 l') j))), ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  congr 1
  rw [Finset.prod_mul_distrib, L2, L2, zt_blk, zt_blk]
  have e : ∀ (ν : PV ((h + h) * m)) j, bk2 (LA (Eq2 (h + h) m) c2 ν) j = aL (c2 j) (bk2 ν j) :=
    fun ν j => LA_apply (Eq2 (h + h) m) c2 ν j
  simp only [e]

lemma avg1 (π : Fin m → Fin 6) (l l' : PV ((h + h) * m)) :
    (1 / (Fintype.card (Fin m → CliffordLabel (h + h)) : ℝ)) * ∑ c1 : Fin m → CliffordLabel (h + h),
      ∏ j, chi (π j) (bk2 (LA (Eq1 (h + h) m) c1 l) j) (bk2 (LA (Eq1 (h + h) m) c1 l') j) =
    ∏ j, MF (FF (π ((finRotate m).symm j)) (π j)) (bk l j) (bk l' j) := by
  simp only [regroup]
  have e : ∀ (c : Fin m → CliffordLabel (h + h)) (ν : PV ((h + h) * m)) j,
      bk (LA (Eq1 (h + h) m) c ν) j = aL (c j) (bk ν j) := fun c ν j => LA_apply (Eq1 (h + h) m) c ν j
  simp only [e, MF]
  exact avg_prod (fun j c => FF (π ((finRotate m).symm j)) (π j) (aL c (bk l j)) (aL c (bk l' j)))

lemma tau_formula (hh : 1 ≤ h) (l l' : PV ((h + h) * m)) :
    (((2 : ℝ) ^ (h + h) + 1) * (2 ^ (h + h) + 2)) ^ m * tau l l' =
      ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
        (∏ j, tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)) * ∏ j, chi (σ j) (bk l j) (bk l' j) := by
  have h1 : ∀ c1 : Fin m → CliffordLabel (h + h), (((2 : ℝ) ^ (h + h) + 1) * (2 ^ (h + h) + 2)) ^ m *
      ∏ j, MF (fun p q => zt p * zt q) (bk2 (LA (Eq1 (h + h) m) c1 l) j) (bk2 (LA (Eq1 (h + h) m) c1 l') j) =
      ∑ π : Fin m → Fin 6, ∏ j, chi (π j) (bk2 (LA (Eq1 (h + h) m) c1 l) j) (bk2 (LA (Eq1 (h + h) m) c1 l') j) := by
    intro c1
    rw [← sum_prod (fun j s => chi s (bk2 (LA (Eq1 (h + h) m) c1 l) j) (bk2 (LA (Eq1 (h + h) m) c1 l') j))]
    simp only [← layer2 (show 2 ≤ h + h by omega), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, mul_pow]
  rw [tau_avg, mul_left_comm, Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [avg1]
  simp only [layer1 hh]
  rw [sum_prod (fun j r => tc (2 ^ h) (π ((finRotate m).symm j)) (π j) r * chi r (bk l j) (bk l' j))]
  exact Finset.sum_congr rfl fun σ _ => Finset.prod_mul_distrib
end
end TL

end part_T10

section part_T12

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

namespace TL
section exp
variable {n : ℕ}

/-- operator with given Pauli coefficients -/
noncomputable def pe (a : PV n → ℂ) : Op n := ∑ l, a l • pv l

lemma tr_pvpv (l m : PV n) : (pv l * pv m).trace = if l = m then (2 : ℂ) ^ n else 0 := by
  by_cases h : l = m
  · subst h; rw [if_pos rfl, pv_sq, ← pv_zero, pv_trace, if_pos rfl]
  · rw [if_neg h, pv_mul, Matrix.trace_smul, pv_trace, if_neg (by rwa [add_eq_zero_iff']), smul_zero]

lemma pe_ex (X : Op n) : ∃ a : PV n → ℂ, X = pe a := by
  let g : Op n →ₗ[ℂ] Op n := ∑ l : PV n,
    ((((2 : ℂ) ^ n)⁻¹ • (Matrix.traceLinearMap (Bits n) ℂ ℂ).comp (LinearMap.mulLeft ℂ (pv l : Op n)))).smulRight (pv l)
  have hg : ∀ Y, g Y = ∑ l : PV n, (((2 : ℂ) ^ n)⁻¹ * (pv l * Y).trace) • pv l := by
    intro Y
    simp only [g, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
  have h : g = LinearMap.id := by
    apply pauli_ext
    intro x
    rw [hg, pauli_pv, LinearMap.id_apply]
    simp only [tr_pvpv]
    rw [Finset.sum_eq_single (fun i => (x.1 i, x.2 i))]
    · rw [if_pos rfl, inv_mul_cancel₀ (by positivity), one_smul]
    · intro l _ hl; rw [if_neg hl]; simp
    · simp
  refine ⟨fun l => ((2 : ℂ) ^ n)⁻¹ * (pv l * X).trace, ?_⟩
  have := hg X
  rw [h, LinearMap.id_apply] at this
  exact this

lemma fr_tr (A : Op n) : (frobSq A : ℂ) = (star A * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma pe_star (a : PV n → ℂ) : star (pe a) = pe (fun l => star (a l)) := by
  simp only [pe, star_sum, star_smul, pv_star]

lemma pe_mul (a b : PV n → ℂ) : pe a * pe b = ∑ l, ∑ m, (a l * b m) • (pv l * pv m) := by
  simp only [pe, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]

lemma pe_frob (a : PV n → ℂ) : frobSq (pe a) = 2 ^ n * ∑ l, ‖a l‖ ^ 2 := by
  have h : (frobSq (pe a) : ℂ) = ((2 ^ n * ∑ l, ‖a l‖ ^ 2 : ℝ) : ℂ) := by
    rw [fr_tr, pe_star, pe_mul]
    simp only [Matrix.trace_sum, Matrix.trace_smul, tr_pvpv, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.star_def, Complex.conj_mul', mul_comm]
  exact_mod_cast h

/-- the Pauli form of a vector -/
noncomputable def Bf (v : Bits n → ℂ) (l m : PV n) : ℂ := braket v ((pv l * pv m).mulVec v)

lemma vn_quad (A : Op n) (v : Bits n → ℂ) : (vnormSq (A.mulVec v) : ℂ) = braket v ((star A * A).mulVec v) := by
  rw [← bk_self, ← Matrix.mulVec_mulVec, bk_adj (star A), star_star]

lemma bk_sum {κ : Type} (s : Finset κ) (c : κ → ℂ) (A : κ → Op n) (v : Bits n → ℂ) :
    braket v ((∑ i ∈ s, c i • A i).mulVec v) = ∑ i ∈ s, c i * braket v ((A i).mulVec v) := by
  simp only [← tr_mul_kb, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

lemma pe_quad (a : PV n → ℂ) (v : Bits n → ℂ) :
    (vnormSq ((pe a).mulVec v) : ℂ) = ∑ l, ∑ m, star (a l) * a m * Bf v l m := by
  rw [vn_quad, pe_star, pe_mul, ← Finset.sum_product', bk_sum, Finset.sum_product]
  rfl

lemma Bf_eq (v : Bits n → ℂ) (l m : PV n) : Bf v l m =
    ∑ a, ∑ b : Fin n → Fin 2, ∑ c, star (v a) * (∏ i, p1 (l i) (a i) (b i)) * (∏ i, p1 (m i) (b i) (c i)) * v c := by
  simp only [Bf, braket, ← Matrix.mulVec_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [pv, Matrix.of_apply]; ring

lemma vn_fr (A : Op n) (v : Bits n → ℂ) : vnormSq (A.mulVec v) ≤ frobSq A * vnormSq v := by
  rw [vnormSq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := bk_cs (fun b => star (A a b)) v
  have e : braket (fun b => star (A a b)) v = A.mulVec v a := by
    simp [braket, Matrix.mulVec, dotProduct]
  rw [e] at h
  simpa [vnormSq] using h
end exp

section second
variable {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι}

open scoped MatrixOrder in
lemma psd_kb {ρ : Op n} (h : ρ.PosSemidef) : ∃ V : Bits n → Bits n → ℂ, ρ = ∑ r, ketbra (V r) (V r) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun r x => star (B r x), ?_⟩
  rw [hB]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply, ketbra,
    Matrix.vecMulVec_apply, Pi.star_apply, star_star]

/-- from the vector bound for the dephasings to the second moment -/
lemma second_of_core (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {K : ℝ}
    (hK : ∀ (A : Op n) (v : Bits n → ℂ), ∑ i, E.w.prob i * vnormSq ((Phi E i A).mulVec v) ≤
      K * frobSq (measChannel E A) * vnormSq v) {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (O : Op n) :
    ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 ≤ K * frobSq O := by
  obtain ⟨V, hV⟩ := psd_kb hρ.1
  have h1 : ∀ v : Bits n → ℂ, ∑ i, ∑ b, E.w.prob i * (diagEntry E i (ketbra v v) b).re *
      ‖(O * shadow E (i, b)).trace‖ ^ 2 ≤ K * frobSq O * vnormSq v := by
    intro v
    have := hK (measChannelInv E O) v
    rw [mc_inv E h] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (E.w.nonneg i).lt_or_eq with hi | hi
    · rw [← Phi_inv hCl h i hi, ← Dbar_eq, Dbar_vec hCl h O i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp [← hi]
  have h2 : ∀ i b, diagEntry E i ρ b = ∑ r, diagEntry E i (ketbra (V r) (V r)) b := by
    intro i b
    rw [hV]
    simp only [diagEntry, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  have h3 : ∑ r, vnormSq (V r) = 1 := by
    have := hρ.2
    rw [hV, Matrix.trace_sum] at this
    simp only [kb_trace, bk_self] at this
    exact_mod_cast this
  rw [Fintype.sum_prod_type]
  calc _ = ∑ r, ∑ i, ∑ b, E.w.prob i * (diagEntry E i (ketbra (V r) (V r)) b).re *
      ‖(O * shadow E (i, b)).trace‖ ^ 2 := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [snapProb, h2, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ r, K * frobSq O * vnormSq (V r) := Finset.sum_le_sum fun r _ => h1 _
    _ = _ := by rw [← Finset.mul_sum, h3, mul_one]
end second
end TL

end part_T12

end

section

section part_T11

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open ShadowBootstrap

namespace TL
section
variable {h m : ℕ} [Fintype (CliffordLabel (h + h))]

lemma zt01 {n : ℕ} (p : PV n) : zt p = 0 ∨ zt p = 1 := by
  by_cases hp : ∀ i, (p i).1 = 0
  · right; exact Finset.prod_eq_one fun i _ => if_pos (hp i)
  · push Not at hp
    obtain ⟨j, hj⟩ := hp
    left; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
lemma zt_0 {n : ℕ} : zt (0 : PV n) = 1 := Finset.prod_eq_one fun i _ => if_pos rfl

/-- the visibility of a label -/
noncomputable def vis (l : PV ((h + h) * m)) : ℝ :=
  ∑ c, (twoLayer (h + h) m).w.prob c * zt (L2 c l)

omit [Fintype (CliffordLabel (h + h))] in
lemma L2_zero (c : (Fin m → CliffordLabel (h + h)) × (Fin m → CliffordLabel (h + h))) :
    L2 c (0 : PV ((h + h) * m)) = 0 := by rw [L2, LA_zero, LA_zero]

lemma vis_eq (l : PV ((h + h) * m)) : vis l = tau l 0 :=
  Finset.sum_congr rfl fun c _ => by rw [L2_zero, zt_0, mul_one]

def g2 : Fin 2 → Fin 6 := ![4, 1]

lemma vis2 (hh : 1 ≤ h) (p : PV (h + h)) : ((2 : ℝ) ^ (h + h) + 1) * MF (fun p q => zt p * zt q) p 0 =
    ∑ s, chi (g2 s) p 0 := by
  have h2 := layer2 (show 2 ≤ h + h by omega) p 0
  have hD : (0 : ℝ) < 2 ^ (h + h) + 2 := by positivity
  apply mul_left_cancel₀ hD.ne'
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (h + h) + 2), h2, Fin.sum_univ_two, Fin.sum_univ_six]
  change _ = ((2 : ℝ) ^ (h + h) + 2) * (chi 4 p 0 + chi 1 p 0)
  rw [chi0, chi1, chi2, chi3, chi4, chi5, sg_comm, sg_zero]
  by_cases hp : p = 0
  · simp [hp]; ring
  · simp [hp]; ring

omit [Fintype (CliffordLabel (h + h))] in
lemma tcsum {d : ℝ} (hd : d ≠ 0) {s s' : Fin 6} (hs : s ≠ s') :
    tc d s s' 2 * d ^ 2 + tc d s s' 4 + tc d s s' 5 = Wp d s s' := by
  simp only [tc, if_neg hs, tt]; field_simp; ring

lemma mfA (hh : 1 ≤ h) (p : PV (h + h)) (s s' : Fin 2) :
    MF (FF (g2 s) (g2 s')) p 0 = A2 (2 ^ h) (decide (p = 0)) s s' := by
  have hd : (2 : ℝ) ≤ 2 ^ h := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hh
  have e2 : (2 : ℝ) ^ (h + h) = (2 ^ h) ^ 2 := by rw [← two_mul, mul_comm, pow_mul]
  have key : ∀ d : ℝ, 2 ≤ d → d ^ 4 - 1 ≠ 0 := by
    intro d hd
    have : (2 : ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd 4
    norm_num at this; linarith
  have k := key _ hd
  by_cases hp : p = 0
  · subst hp
    have : MF (FF (g2 s) (g2 s')) (0 : PV (h + h)) 0 = FF (g2 s) (g2 s') (0 : PV (h + h)) 0 := by
      have hN : (Fintype.card (CliffordLabel (h + h)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hz : ∀ c : CliffordLabel (h + h), aL c 0 = 0 := fun c => (aL_spec c).zero
      simp only [MF, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [this, FF00]
    fin_cases s <;> fin_cases s' <;> simp [g2, ec, A2]
  · rw [layer1 hh, Fin.sum_univ_six, chi0, chi1, chi2, chi3, chi4, chi5, sg_comm, sg_zero, e2]
    simp only [hp, false_and, if_false, if_true, decide_false, mul_zero, mul_one, zero_add, add_zero]
    generalize (2 : ℝ) ^ h = d at *
    have d0 : d ≠ 0 := by linarith
    have d1 : d ^ 2 + 1 ≠ 0 := by positivity
    have e : (d ^ 3 - d) / (d ^ 4 - 1) = d / (d ^ 2 + 1) := by
      rw [div_eq_div_iff k d1]; ring
    fin_cases s <;> fin_cases s'
    · simp [g2, tc, A2]
    · have : Wp d 4 1 = d / (d ^ 2 + 1) := by rw [← e]; simp [Wp, ea, ec]
      change tc d 4 1 2 * d ^ 2 + tc d 4 1 4 + tc d 4 1 5 = A2 d false 0 1
      rw [tcsum d0 (by decide), this]; simp [A2]
    · have : Wp d 1 4 = d / (d ^ 2 + 1) := by rw [← e]; simp [Wp, ea, ec]
      change tc d 1 4 2 * d ^ 2 + tc d 1 4 4 + tc d 1 4 5 = A2 d false 1 0
      rw [tcsum d0 (by decide), this]; simp [A2]
    · simp [g2, tc, A2]

/-- hole flags of a label -/
noncomputable def zf (l : PV ((h + h) * m)) (t : ℕ) : Bool :=
  if ht : t < m then decide (bk l ⟨t, ht⟩ = 0) else false
omit [Fintype (CliffordLabel (h + h))] in
lemma zf_fin (l : PV ((h + h) * m)) (j : Fin m) : zf l j = decide (bk l j = 0) := by
  rw [zf, dif_pos j.2]

noncomputable def NN (l : PV ((h + h) * m)) : ℝ :=
  ∑ w : Fin m → Fin 2, ∏ j : Fin m, A2 (2 ^ h) (zf l j) (w ((finRotate m).symm j)) (w j)

lemma vis_formula (hh : 1 ≤ h) (l : PV ((h + h) * m)) :
    ((2 : ℝ) ^ (h + h) + 1) ^ m * vis l = NN l := by
  have hb : ∀ (c1 : Fin m → CliffordLabel (h + h)) j, bk2 (LA (Eq1 (h + h) m) c1 (0 : PV ((h + h) * m))) j = 0 := by
    intro c j; rw [LA_zero]; rfl
  have h1 : ∀ c1 : Fin m → CliffordLabel (h + h), ((2 : ℝ) ^ (h + h) + 1) ^ m *
      ∏ j, MF (fun p q => zt p * zt q) (bk2 (LA (Eq1 (h + h) m) c1 l) j)
        (bk2 (LA (Eq1 (h + h) m) c1 (0 : PV ((h + h) * m))) j) =
      ∑ w : Fin m → Fin 2, ∏ j, chi (g2 (w j)) (bk2 (LA (Eq1 (h + h) m) c1 l) j)
        (bk2 (LA (Eq1 (h + h) m) c1 (0 : PV ((h + h) * m))) j) := by
    intro c1
    simp only [hb]
    rw [← sum_prod (fun j s => chi (g2 s) (bk2 (LA (Eq1 (h + h) m) c1 l) j) 0)]
    simp only [← vis2 hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [vis_eq, tau_avg, mul_left_comm, Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum, NN]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [avg1 (fun j => g2 (w j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : bk (0 : PV ((h + h) * m)) j = 0 := rfl
  rw [this, mfA hh, zf_fin]

omit [Fintype (CliffordLabel (h + h))] in
lemma NN_ge (l : PV ((h + h) * m)) : 1 ≤ NN l := by
  have hd : (0 : ℝ) ≤ 2 ^ h := by positivity
  have := Finset.single_le_sum (f := fun w : Fin m → Fin 2 =>
    ∏ j : Fin m, A2 (2 ^ h) (zf l j) (w ((finRotate m).symm j)) (w j))
    (fun w _ => Finset.prod_nonneg fun j _ => A2_nonneg hd _ _ _) (Finset.mem_univ (fun _ => 0))
  refine le_trans (le_of_eq ?_) this
  symm
  refine Finset.prod_eq_one fun j _ => ?_
  cases zf l j <;> simp [A2]

lemma vis_pos (hh : 1 ≤ h) (l : PV ((h + h) * m)) : 0 < vis l := by
  have h1 := vis_formula hh l
  have h2 := NN_ge l
  have h3 : (0 : ℝ) < ((2 : ℝ) ^ (h + h) + 1) ^ m := by positivity
  by_contra hc
  nlinarith [mul_nonneg h3.le (sub_nonneg.mpr (not_lt.mp hc))]

/-- total weights of the two copies -/
noncomputable def YY (l : PV ((h + h) * m)) : ℝ :=
  ∑ π : Fin m → Fin 6, ∏ j : Fin m, BB (2 ^ h) (zf l j) (π ((finRotate m).symm j)) (π j)

noncomputable def w1 (d : ℝ) (z : Bool) (r : Fin 6) : ℝ := if r < 2 then (if z then d ^ 2 else 0) else 1
noncomputable def w2 (d : ℝ) (z : Bool) (r : Fin 6) : ℝ := w1 d z (sw r)

omit [Fintype (CliffordLabel (h + h))] in
lemma YY1 (l : PV ((h + h) * m)) : ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
    (∏ j, |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)|) * ∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j) = YY l := by
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [← sum_prod (fun j r => |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) r| * w1 (2 ^ h) (zf l j) r)]
  refine Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm]; rfl

def swE : Fin 6 ≃ Fin 6 := ⟨sw, sw, sw_sw, sw_sw⟩
omit [Fintype (CliffordLabel (h + h))] in
lemma YY2 (l : PV ((h + h) * m)) : ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
    (∏ j, |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)|) * ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j) = YY l := by
  rw [← YY1, ← (Equiv.arrowCongr (Equiv.refl (Fin m)) swE).sum_comp]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin m)) swE).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ (f : Fin m → Fin 6) j, (Equiv.arrowCongr (Equiv.refl (Fin m)) swE) f j = sw (f j) := fun _ _ => rfl
  simp only [e, tc_sw, w2, sw_sw]

omit [Fintype (CliffordLabel (h + h))] in
lemma YY_le (hm : 0 < m) (hd : (1000 : ℝ) ≤ 2 ^ h) (l : PV ((h + h) * m)) :
    YY l ≤ 72 * (1 + 6 / 2 ^ h) ^ m * NN l ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have := transfer hd (show (0 : ℝ) ≤ 5 by norm_num) m (z := zf l) (B := fun t => BB (2 ^ h) (zf l t))
    (fun t => BB_RB hd _)
  rw [← run_cyc, ← run_cyc] at this
  have e : (5 : ℝ) + 1 = 6 := by norm_num
  rw [e] at this
  exact this

end
end TL

end part_T11

section part_T13

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open ShadowBootstrap

namespace TL
section
variable {h m : ℕ} [Fintype (CliffordLabel (h + h))]

lemma tl_cliff : IsCliffordPrimitive (twoLayer (h + h) m) := fun c _ => clifford_of_acts (L2_acts c)

lemma Phi_pe (c) (a : PV ((h + h) * m) → ℂ) :
    Phi (twoLayer (h + h) m) c (pe a) = pe (fun l => a l * (zt (L2 c l) : ℂ)) := by
  simp only [pe, map_sum, map_smul, Phi_pv _ (L2_acts c), smul_smul]

lemma mc_pe (a : PV ((h + h) * m) → ℂ) :
    measChannel (twoLayer (h + h) m) (pe a) = pe (fun l => a l * (vis l : ℂ)) := by
  rw [mc_eq_Phi]
  simp only [Phi_pe]
  simp only [pe, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, vis, Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by push_cast; ring

lemma mc_unit (hh : 1 ≤ h) : IsUnit (measChannel (twoLayer (h + h) m)) := by
  rw [LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top]
  intro X
  obtain ⟨a, rfl⟩ := pe_ex X
  refine ⟨pe (fun l => a l * ((vis l : ℂ))⁻¹), ?_⟩
  rw [mc_pe]
  congr 1
  funext l
  have : (vis l : ℂ) ≠ 0 := by exact_mod_cast (vis_pos hh l).ne'
  rw [mul_assoc, inv_mul_cancel₀ this, mul_one]

/-- per-qubit characters of a block assignment -/
noncomputable def sx (σ : Fin m → Fin 6) (x : Fin ((h + h) * m)) : Fin 6 := σ ((Eq1 (h + h) m).symm x).1

omit [Fintype (CliffordLabel (h + h))] in
lemma sx_prod {M : Type} [CommMonoid M] (σ : Fin m → Fin 6) (f : Fin 6 → Fin ((h + h) * m) → M) :
    ∏ x, f (sx σ x) x = ∏ j, ∏ i, f (σ j) (Eq1 (h + h) m (j, i)) := by
  rw [prod_blk (Eq1 (h + h) m)]
  simp only [sx, Equiv.symm_apply_apply]

omit [Fintype (CliffordLabel (h + h))] in
lemma wt_blk (t : Bool) (p : PV (h + h)) : ∏ i, wt t (p i) =
    ((2 : ℝ) ^ h) ^ 2 * (if t then (if p = 0 then ((2 : ℝ) ^ h) ^ 2 else 0) else 1) := by
  have e2 : (2 : ℝ) ^ (h + h) = (2 ^ h) ^ 2 := by rw [← two_mul, mul_comm, pow_mul]
  have e4 : (4 : ℝ) ^ (h + h) = (2 ^ h) ^ 2 * (2 ^ h) ^ 2 := by
    rw [← e2, ← mul_pow]; norm_num
  cases t
  · simp only [wt, Bool.false_eq_true, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one, e2]
  · simp only [wt, if_true, Finset.prod_ite_zero, all0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e4,
      mul_ite, mul_zero]

omit [Fintype (CliffordLabel (h + h))] in
lemma GA (σ : Fin m → Fin 6) (a : PV ((h + h) * m) → ℂ) : G (fun x => tA (sx σ x)) a =
    (((2 : ℝ) ^ h) ^ 2) ^ m * ∑ l, ‖a l‖ ^ 2 * ∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j) := by
  rw [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sx_prod σ (fun s x => wt (tA s) (l x)), mul_left_comm]
  congr 1
  have : ∀ j, ∏ i, wt (tA (σ j)) (l (Eq1 (h + h) m (j, i))) = ((2 : ℝ) ^ h) ^ 2 * w1 (2 ^ h) (zf l j) (σ j) := by
    intro j
    rw [show (∏ i, wt (tA (σ j)) (l (Eq1 (h + h) m (j, i)))) = ∏ i, wt (tA (σ j)) (bk l j i) from rfl,
      wt_blk, zf_fin, w1]
    have : tA (σ j) = decide (σ j < 2) := by generalize σ j = r; revert r; decide
    rw [this]; simp only [decide_eq_true_eq]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype (CliffordLabel (h + h))] in
lemma GB (σ : Fin m → Fin 6) (a : PV ((h + h) * m) → ℂ) : G (fun x => tB (sx σ x)) a =
    (((2 : ℝ) ^ h) ^ 2) ^ m * ∑ l, ‖a l‖ ^ 2 * ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j) := by
  rw [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sx_prod σ (fun s x => wt (tB s) (l x)), mul_left_comm]
  congr 1
  have : ∀ j, ∏ i, wt (tB (σ j)) (l (Eq1 (h + h) m (j, i))) = ((2 : ℝ) ^ h) ^ 2 * w2 (2 ^ h) (zf l j) (σ j) := by
    intro j
    rw [show (∏ i, wt (tB (σ j)) (l (Eq1 (h + h) m (j, i)))) = ∏ i, wt (tB (σ j)) (bk l j i) from rfl,
      wt_blk, zf_fin, w2, w1]
    have : tB (σ j) = decide (sw (σ j) < 2) := by generalize σ j = r; revert r; decide
    rw [this]; simp only [decide_eq_true_eq]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- the averaged dephasing form -/
lemma avg_form (a : PV ((h + h) * m) → ℂ) (v : Bits ((h + h) * m) → ℂ) :
    ((∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c (pe a)).mulVec v) : ℝ) : ℂ) =
      ∑ l, ∑ l', star (a l) * a l' * (tau l l' : ℂ) * Bf v l l' := by
  push_cast
  simp only [Phi_pe, pe_quad, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [tau, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

lemma avg_qf (hh : 1 ≤ h) (a : PV ((h + h) * m) → ℂ) (v : Bits ((h + h) * m) → ℂ) :
    (((((2 : ℝ) ^ (h + h) + 1) * (2 ^ (h + h) + 2)) ^ m : ℝ) : ℂ) *
      ((∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c (pe a)).mulVec v) : ℝ) : ℂ) =
    ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
      ((∏ j, tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j) : ℝ) : ℂ) *
        qf (sx σ) v v (fun l => star (a l)) a := by
  have hq : ∀ σ : Fin m → Fin 6, qf (sx σ) v v (fun l => star (a l)) a = ∑ l, ∑ l', star (a l) * a l' *
      ((∏ j, chi (σ j) (bk l j) (bk l' j) : ℝ) : ℂ) * Bf v l l' := by
    intro σ
    rw [qf]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [Bf_eq, sx_prod σ (fun s x => ch1 s (l x) (l' x))]
    simp only [Finset.mul_sum]
    rfl
  rw [avg_form]
  simp only [hq, Finset.mul_sum]
  calc _ = ∑ l, ∑ l', ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
      ((∏ j, tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j) : ℝ) : ℂ) * (star (a l) * a l' *
      ((∏ j, chi (σ j) (bk l j) (bk l' j) : ℝ) : ℂ) * Bf v l l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        have := congrArg (fun x : ℝ => (x : ℂ)) (tau_formula hh l l')
        rw [show ∀ x y z w t : ℂ, t * (x * y * z * w) = (t * z) * (x * y * w) from fun x y z w t => by ring,
          ← Complex.ofReal_mul, this]
        push_cast
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = _ := by
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]

omit [Fintype (CliffordLabel (h + h))] in
lemma qf_le (σ : Fin m → Fin 6) (a : PV ((h + h) * m) → ℂ) (v : Bits ((h + h) * m) → ℂ) :
    ‖qf (sx σ) v v (fun l => star (a l)) a‖ ≤ vnormSq v * ((((2 : ℝ) ^ h) ^ 2) ^ m * (∑ l, ‖a l‖ ^ 2 *
      (∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j) + ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j)) / 2)) := by
  have h1 := main_bound (sx σ) v v (fun l => star (a l)) a
  rw [show G (fun i => tA (sx σ i)) (fun l => star (a l)) = G (fun i => tA (sx σ i)) a by
    simp only [G, norm_star]] at h1
  have g1 := G_nonneg (fun i => tA (sx σ i)) a
  have g2 := G_nonneg (fun i => tB (sx σ i)) a
  have hv := vn_nonneg v
  have e : vnormSq v * ((((2 : ℝ) ^ h) ^ 2) ^ m * (∑ l, ‖a l‖ ^ 2 *
      (∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j) + ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j)) / 2)) =
      vn v * ((G (fun i => tA (sx σ i)) a + G (fun i => tB (sx σ i)) a) / 2) := by
    rw [GA, GB, ← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
    simp only [mul_add]; rfl
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  refine h1.trans ?_
  nlinarith [mul_nonneg (mul_nonneg hv hv) (sq_nonneg (G (fun i => tA (sx σ i)) a - G (fun i => tB (sx σ i)) a))]

lemma core1 (hh : 1 ≤ h) (hm : 0 < m) (hd : (1000 : ℝ) ≤ 2 ^ h) (A : Op ((h + h) * m))
    (v : Bits ((h + h) * m) → ℂ) :
    ∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c A).mulVec v) ≤
      72 * (1 + 6 / 2 ^ h) ^ m * frobSq (measChannel (twoLayer (h + h) m) A) * vnormSq v := by
  obtain ⟨a, rfl⟩ := pe_ex A
  set S := ∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c (pe a)).mulVec v) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => mul_nonneg ((twoLayer (h + h) m).w.nonneg c) (_root_.vn_nonneg _)
  have hv : 0 ≤ vnormSq v := _root_.vn_nonneg v
  have e2 : (2 : ℝ) ^ (h + h) = (2 ^ h) ^ 2 := by rw [← two_mul, mul_comm, pow_mul]
  set D : ℝ := (2 : ℝ) ^ (h + h) with hD
  have hD0 : 0 < D := by positivity
  set r : ℝ := 72 * (1 + 6 / 2 ^ h) ^ m with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : ((D + 1) * (D + 2)) ^ m * S ≤ vnormSq v * (D ^ m * ∑ l, ‖a l‖ ^ 2 * YY l) := by
    have hq := avg_qf hh a v
    rw [← hS, ← hD, ← Complex.ofReal_mul] at hq
    have h2 : ((D + 1) * (D + 2)) ^ m * S = ‖((((D + 1) * (D + 2)) ^ m * S : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2, hq]
    calc _ ≤ ∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6, (∏ j, |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)|) *
          (vnormSq v * (D ^ m * (∑ l, ‖a l‖ ^ 2 *
            (∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j) + ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j)) / 2))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun σ _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod, e2]
          exact mul_le_mul_of_nonneg_left (qf_le σ a v) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = vnormSq v * (D ^ m * ∑ l, ‖a l‖ ^ 2 * ((
          (∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6, (∏ j, |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)|) *
            ∏ j : Fin m, w1 (2 ^ h) (zf l j) (σ j)) + (∑ π : Fin m → Fin 6, ∑ σ : Fin m → Fin 6,
            (∏ j, |tc (2 ^ h) (π ((finRotate m).symm j)) (π j) (σ j)|) * ∏ j : Fin m, w2 (2 ^ h) (zf l j) (σ j))) / 2)) := by
          simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun π _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => ?_
          ring
      _ = _ := by simp only [YY1, YY2, add_self_div_two]
  have h3 : ∀ l : PV ((h + h) * m), YY l ≤ r * ((D + 1) * (D + 2)) ^ m * vis l ^ 2 := by
    intro l
    refine (YY_le hm hd l).trans ?_
    rw [← vis_formula hh l, ← hD, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr0) (sq_nonneg _)
    rw [← pow_mul, mul_comm m 2, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
  rw [mc_pe, pe_frob]
  have h4 : ∑ l, ‖a l‖ ^ 2 * YY l ≤ r * ((D + 1) * (D + 2)) ^ m * ∑ l, ‖a l * (vis l : ℂ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have en : ‖a l * (vis l : ℂ)‖ ^ 2 = ‖a l‖ ^ 2 * vis l ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [en]
    calc _ ≤ ‖a l‖ ^ 2 * (r * ((D + 1) * (D + 2)) ^ m * vis l ^ 2) := mul_le_mul_of_nonneg_left (h3 l) (by positivity)
      _ = _ := by ring
  have h5 : (2 : ℝ) ^ ((h + h) * m) = D ^ m := by rw [hD, ← pow_mul]
  rw [h5]
  have hpos : 0 < ((D + 1) * (D + 2)) ^ m := by positivity
  refine le_of_mul_le_mul_left (h1.trans ?_) hpos
  calc _ ≤ vnormSq v * (D ^ m * (r * ((D + 1) * (D + 2)) ^ m * ∑ l, ‖a l * (vis l : ℂ)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) hv
    _ = _ := by ring

lemma core2 (hh : 1 ≤ h) (A : Op ((h + h) * m)) (v : Bits ((h + h) * m) → ℂ) :
    ∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c A).mulVec v) ≤
      (((2 : ℝ) ^ (h + h) + 1) ^ m) ^ 2 * frobSq (measChannel (twoLayer (h + h) m) A) * vnormSq v := by
  obtain ⟨a, rfl⟩ := pe_ex A
  set K : ℝ := ((2 : ℝ) ^ (h + h) + 1) ^ m with hK
  have h1 : ∀ c, vnormSq ((Phi (twoLayer (h + h) m) c (pe a)).mulVec v) ≤
      K ^ 2 * frobSq (measChannel (twoLayer (h + h) m) (pe a)) * vnormSq v := by
    intro c
    refine (vn_fr _ v).trans (mul_le_mul_of_nonneg_right ?_ (_root_.vn_nonneg v))
    rw [Phi_pe, mc_pe, pe_frob, pe_frob, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : 1 ≤ K * vis l := by rw [hK, vis_formula hh]; exact NN_ge l
    have h3 : zt (L2 c l) ^ 2 ≤ 1 := by rcases zt01 (L2 c l) with e | e <;> rw [e] <;> norm_num
    calc _ ≤ ‖a l‖ ^ 2 * (K * vis l) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          nlinarith
      _ = _ := by ring
  calc _ ≤ ∑ c, (twoLayer (h + h) m).w.prob c *
        (K ^ 2 * frobSq (measChannel (twoLayer (h + h) m) (pe a)) * vnormSq v) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h1 c) ((twoLayer (h + h) m).w.nonneg c)
    _ = _ := by rw [← Finset.sum_mul, (twoLayer (h + h) m).w.sum_eq_one, one_mul]
end

/-- the constant -/
noncomputable def CC (c : ℝ) : ℝ := 72 * Real.exp (6 / c) + ((1000001 : ℝ) ^ ⌈1000 / c⌉₊) ^ 2

theorem uniform_core {c : ℝ} (hc : 0 < c) (h m : ℕ) [Fintype (CliffordLabel (h + h))] (hh : 1 ≤ h) (hm : 0 < m)
    (hb : c * (((h + h) * m : ℕ) : ℝ) ≤ ((h + h : ℕ) : ℝ) * 2 ^ ((h + h) / 2)) (A : Op ((h + h) * m))
    (v : Bits ((h + h) * m) → ℂ) :
    ∑ c, (twoLayer (h + h) m).w.prob c * vnormSq ((Phi (twoLayer (h + h) m) c A).mulVec v) ≤
      CC c * frobSq (measChannel (twoLayer (h + h) m) A) * vnormSq v := by
  have hm' : c * m ≤ 2 ^ h := by
    have h2 : (h + h) / 2 = h := by omega
    rw [h2] at hb
    have h0 : (0 : ℝ) < ((h + h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h + h)
    refine le_of_mul_le_mul_left ?_ h0
    calc _ = c * (((h + h) * m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := hb
  have hF := mul_nonneg (fr_nonneg (measChannel (twoLayer (h + h) m) A)) (_root_.vn_nonneg v)
  have hd0 : (0 : ℝ) < 2 ^ h := by positivity
  have e1 : 0 ≤ 72 * Real.exp (6 / c) := by positivity
  have e2 : 0 ≤ ((1000001 : ℝ) ^ ⌈1000 / c⌉₊) ^ 2 := by positivity
  rw [CC, mul_assoc]
  by_cases hd : (1000 : ℝ) ≤ 2 ^ h
  · refine (core1 hh hm hd A v).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hF
    have : (1 + 6 / (2 : ℝ) ^ h) ^ m ≤ Real.exp (6 / c) := by
      calc _ ≤ (Real.exp (6 / 2 ^ h)) ^ m := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (6 / (2 : ℝ) ^ h)]) m
        _ = Real.exp (m * (6 / 2 ^ h)) := (Real.exp_nat_mul _ _).symm
        _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          rw [← mul_div_assoc, div_le_div_iff₀ hd0 hc]; nlinarith
    linarith
  · refine (core2 hh A v).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hF
    push Not at hd
    have h3 : (2 : ℝ) ^ (h + h) + 1 ≤ 1000001 := by rw [pow_add]; nlinarith
    have h4 : m ≤ ⌈1000 / c⌉₊ := by
      have : (m : ℝ) ≤ ⌈1000 / c⌉₊ := by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [le_div_iff₀ hc]; linarith
      exact_mod_cast this
    have h5 : ((2 : ℝ) ^ (h + h) + 1) ^ m ≤ 1000001 ^ ⌈1000 / c⌉₊ :=
      (pow_le_pow_left₀ (by positivity) h3 m).trans (pow_le_pow_right₀ (by norm_num) h4)
    have := pow_le_pow_left₀ (by positivity) h5 2
    linarith

theorem two_layer_second {c : ℝ} (hc : 0 < c) (h m : ℕ) [Fintype (CliffordLabel (h + h))] (hh : 1 ≤ h) (hm : 0 < m)
    (hb : c * (((h + h) * m : ℕ) : ℝ) ≤ ((h + h : ℕ) : ℝ) * 2 ^ ((h + h) / 2)) :
    IsUnit (measChannel (twoLayer (h + h) m)) ∧ ∀ ρ : Op ((h + h) * m), WildeQIT.IsDensityOperator ρ →
      ∀ O : Op ((h + h) * m), ∑ ω, snapProb (twoLayer (h + h) m) ρ ω *
        ‖(O * shadow (twoLayer (h + h) m) ω).trace‖ ^ 2 ≤ CC c * frobSq O :=
  ⟨mc_unit hh, fun _ hρ O => second_of_core tl_cliff (mc_unit hh) (uniform_core hc h m hh hm hb) hρ O⟩
end TL

end part_T13

end

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

lemma var_le_second {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (O : Op n) :
    snapVar E ρ O ≤ ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 := by
  have hs : ∑ ω, snapProb E ρ ω = 1 := by rw [weights_sum hρ.1, hρ.2]; simp
  have h0 : ∀ ω, 0 ≤ snapProb E ρ ω := fun ω =>
    mul_nonneg (E.w.nonneg _) (diag_psd E hρ.1 _ _).1
  have h1 : snapVar E ρ O = ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 - snapMean E ρ O ^ 2 := by
    have : ∀ ω, snapProb E ρ ω * (snapEstimate E O ω - snapMean E ρ O) ^ 2 =
        snapProb E ρ ω * snapEstimate E O ω ^ 2 - 2 * snapMean E ρ O *
          (snapProb E ρ ω * snapEstimate E O ω) + snapProb E ρ ω * snapMean E ρ O ^ 2 := by
      intro ω; ring
    simp only [snapVar, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs]
    have : ∑ ω, snapProb E ρ ω * snapEstimate E O ω = snapMean E ρ O := rfl
    rw [this]; ring
  have h2 : ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 ≤
      ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (h0 ω)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have := sq_nonneg (snapMean E ρ O)
  linarith

lemma tl_var {c : ℝ} (hc : 0 < c) (h m : ℕ) [Fintype (CliffordLabel (h + h))] (hh : 1 ≤ h) (hm : 0 < m)
    (hb : c * (((h + h) * m : ℕ) : ℝ) ≤ ((h + h : ℕ) : ℝ) * 2 ^ ((h + h) / 2)) :
    IsUnit (measChannel (twoLayer (h + h) m)) ∧ VarHyp (twoLayer (h + h) m) (TL.CC c) := by
  obtain ⟨h1, h2⟩ := TL.two_layer_second hc h m hh hm hb
  exact ⟨h1, fun ρ hρ O _ => (var_le_second _ hρ O).trans (h2 ρ hρ O)⟩

section op
variable {α : Type} [Fintype α] [DecidableEq α]
open scoped Matrix.Norms.L2Operator in
lemma op_le_of_quad (A : Matrix α α ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u v : α → ℂ, ‖braket u (A.mulVec v)‖ ≤ c * ((vnormSq u + vnormSq v) / 2)) :
    opNorm A ≤ c := by
  have h0 : ∀ v : α → ℂ, Real.sqrt (vnormSq (A.mulVec v)) ≤ c * Real.sqrt (vnormSq v) := by
    intro v
    set a := Real.sqrt (vnormSq (A.mulVec v)) with ha
    set b := Real.sqrt (vnormSq v) with hb
    have ha2 : a ^ 2 = vnormSq (A.mulVec v) := Real.sq_sqrt (vn_nonneg _)
    have hb2 : b ^ 2 = vnormSq v := Real.sq_sqrt (vn_nonneg _)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have key : ∀ t : ℝ, 0 ≤ t → t * a ^ 2 ≤ c * ((t ^ 2 * a ^ 2 + b ^ 2) / 2) := by
      intro t ht
      have h1 := h ((t : ℂ) • A.mulVec v) v
      have h2 : braket ((t : ℂ) • A.mulVec v) (A.mulVec v) = ((t * a ^ 2 : ℝ) : ℂ) := by
        have : braket ((t : ℂ) • A.mulVec v) (A.mulVec v) =
            (t : ℂ) * braket (A.mulVec v) (A.mulVec v) := by
          simp only [braket, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp; ring
        rw [this, bk_self, ha2]; push_cast; rfl
      rw [h2, vn_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, abs_of_nonneg (by positivity), ← ha2, ← hb2] at h1
      exact h1
    by_cases ha' : a = 0
    · rw [ha']; positivity
    have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha')
    by_cases hb' : b = 0
    · exfalso
      have h3 := key (1 / (c + 1)) (by positivity)
      rw [hb'] at h3
      have h4 : c * (((1 / (c + 1)) ^ 2 * a ^ 2 + 0 ^ 2) / 2) =
          (1 / (c + 1)) * a ^ 2 * (c / (c + 1) / 2) := by field_simp; ring
      rw [h4] at h3
      have h5 : c / (c + 1) / 2 < 1 := by
        rw [div_div, div_lt_one (by positivity)]; linarith
      have h6 : 0 < 1 / (c + 1) * a ^ 2 := by positivity
      nlinarith
    have h3 := key (b / a) (by positivity)
    have h4 : b / a * a ^ 2 = b * a := by field_simp
    have h5 : (b / a) ^ 2 * a ^ 2 = b ^ 2 := by field_simp
    rw [h4, h5] at h3
    have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb')
    have h6 : b * a ≤ b * (c * b) := by nlinarith
    exact le_of_mul_le_mul_left h6 hbpos
  rw [opNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h0 x.ofLp
  rw [vn_eq, vn_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

end op

lemma sm_op {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι} (h : IsUnit (measChannel E)) {CF : ℝ}
    (hC : 0 ≤ CF) (hv : VarHyp E CF) {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) :
    opNorm (shadowSecondMoment E ρ) ≤ (CF + 1) * 2 ^ n := by
  refine op_le_of_quad _ _ (by positivity) fun u v => ?_
  have hp : ∀ ω, 0 ≤ snapProb E ρ ω := fun ω => mul_nonneg (E.w.nonneg _) (diag_psd E hρ.1 _ _).1
  have h1 : ∀ w, ∑ ω, snapProb E ρ ω * vnormSq ((shadow E ω).mulVec w) ≤ (CF + 1) * 2 ^ n * vnormSq w := by
    intro w
    rw [Fintype.sum_prod_type]
    exact sm_vec h hv hρ w
  have h2 : ∀ ω, ‖braket u ((shadow E ω * shadow E ω).mulVec v)‖ ≤
      (vnormSq ((shadow E ω).mulVec u) + vnormSq ((shadow E ω).mulVec v)) / 2 := by
    intro ω
    have hs : star (shadow E ω) = shadow E ω := shadow_star E h ω.1 ω.2
    rw [← Matrix.mulVec_mulVec, bk_adj, hs]
    have h3 := bk_cs ((shadow E ω).mulVec u) ((shadow E ω).mulVec v)
    have a1 := vn_nonneg ((shadow E ω).mulVec u)
    have a2 := vn_nonneg ((shadow E ω).mulVec v)
    refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
    nlinarith [sq_nonneg (vnormSq ((shadow E ω).mulVec u) - vnormSq ((shadow E ω).mulVec v))]
  have h4 : braket u ((shadowSecondMoment E ρ).mulVec v) =
      ∑ ω, ((snapProb E ρ ω : ℝ) : ℂ) * braket u ((shadow E ω * shadow E ω).mulVec v) := by
    simp only [shadowSecondMoment, ← tr_mul_kb, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
  rw [h4]
  calc _ ≤ ∑ ω, snapProb E ρ ω *
        ((vnormSq ((shadow E ω).mulVec u) + vnormSq ((shadow E ω).mulVec v)) / 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp ω)]
        exact mul_le_mul_of_nonneg_left (h2 ω) (hp ω)
    _ = (∑ ω, snapProb E ρ ω * vnormSq ((shadow E ω).mulVec u) +
        ∑ ω, snapProb E ρ ω * vnormSq ((shadow E ω).mulVec v)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ _ := by linarith [h1 u, h1 v]

theorem solution :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (k m : ℕ) [Fintype (CliffordLabel k)],
      2 ≤ k → Even k → 0 < m → c * ((k * m : ℕ) : ℝ) ≤ (k : ℝ) * 2 ^ (k / 2) →
        IsUnit (measChannel (twoLayer k m)) ∧
        ∀ ρ : Op (k * m), WildeQIT.IsDensityOperator ρ →
          opNorm (shadowSecondMoment (twoLayer k m) ρ) ≤ C * 2 ^ (k * m) := by
  intro c hc
  refine ⟨TL.CC c + 1, ?_⟩
  intro k m _ hk he hm hb
  obtain ⟨h, rfl⟩ := he
  obtain ⟨h1, h2⟩ := tl_var hc h m (by omega) hm hb
  exact ⟨h1, fun ρ hρ => sm_op h1 (by unfold TL.CC; positivity) h2 hρ⟩
